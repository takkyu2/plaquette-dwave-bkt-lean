module

public import Plaquette.PAxis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Full covariance of the quadratic replacement using an exact sign identity. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test
open Height hiding flat

variable {n j k d : ℕ} {X Y : Label n} {o x y : Site n} {P Q : Packet n}
    {F : Batch n} {i l : Bool} {t : ℝ}


namespace Picture
variable (e : Picture n)

def mix (u v : Test.Z n) :=
  (1/2:ℂ) • (pulse (u+v) - pulse (u-v))

theorem mix_neg₂ (u v : Test.Z n) : mix u (-v) = -mix u v := by
  rw [mix,mix,sub_neg_eq_add,← sub_eq_add_neg,← neg_sub,smul_neg]

theorem mix_comm (u v : Test.Z n) : mix u v = mix v u := by
  rw [mix,mix,add_comm u,← pulse_neg (u-v),neg_sub]

theorem mix_neg₁ (u v : Test.Z n) : mix (-u) v = -mix u v := by
  rw [mix_comm,mix_neg₂,mix_comm]

theorem mix_sign (a b c : Bool) (u v : Test.Z n) :
    mix (signed a (signed b u)) (signed a (signed c v)) = (sign b*sign c) • mix u v := by
  cases a <;> cases b <;> cases c <;> simp [sign,signed,mix_neg₁,mix_neg₂]

theorem mix_swap (σ : Equiv.Perm Bool) (o : Site n) :
    mix (basis o (σ false)) (basis o (σ true)) = Test.cross o := by
  have hu := σ.injective.ne (show false ≠ true by decide)
  cases h : σ false <;> cases g : σ true
  · exact (hu (h.trans g.symm)).elim
  · rfl
  · exact mix_comm _ _
  exact (hu (h.trans g.symm)).elim

theorem send_mix (u v : Test.Z n) :
    e.send (mix u v) = mix (e.frequency u) (e.frequency v) := by
  rw [mix,mix,send_smul,map_sub,send_pulse,send_pulse,
    frequency_add,frequency_sub,map_div₀,map_ofNat,map_one]

theorem send_cross (o : Site n) :
    e.send (Test.cross o) =
      (sign (e.rev false)*sign (e.rev true)) • Test.cross (e.site o) := by
  change e.send (mix _ _) = _
  rw [send_mix,freq_axis,freq_axis,mix_sign,mix_swap]

theorem swap_pair (σ : Equiv.Perm Bool) (P : Packet n) (o : Site n) :
    amplitude P o (σ false) (σ true) = amplitude P o false true := by
  have hu := σ.injective.ne (show false ≠ true by decide)
  cases h : σ false <;> cases g : σ true
  · exact (hu (h.trans g.symm)).elim
  · rfl
  · rw [amplitude,amplitude]
    congr 1; funext z; simp [second,neutralOnly,mul_comm]
  exact (hu (h.trans g.symm)).elim

theorem send_project (h : SmallAt j X o) (ha : 1000*spanR j < side n)
    (hp : On X (margin j+2) P) :
    e.send (project P o) = project (e.send P) (e.site o) := by
  have he := sum_axes e.dir (fun i => amplitude (e.send P) (e.site o) i i •
    pulse (basis (e.site o) i))
  rw [e.coefficient h ha hp,e.coefficient h ha hp,sign_sq,sign_sq,one_mul,one_mul] at he
  have hm := e.coefficient h ha hp false true
  rw [swap_pair] at hm
  rw [project,project,map_add,map_add,e.send_smul,e.send_smul,e.send_smul,e.send_basis,
    e.send_basis,e.send_cross,he,hm,smul_smul,mul_comm (e.value _)]

end Picture

end Coarse
end Plaquette
