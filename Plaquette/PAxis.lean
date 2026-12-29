module

public import Plaquette.PSupport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The centered two-mode difference is symmetric under interchange and odd in either slot. -/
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

theorem stamp_pair (a : Test.Z n) :
    e.stamp (0,a) = (0,e.frequency a) := by cases h : e.mark <;> simp [stamp,h,signed]

theorem frequency_add (a b : Test.Z n) :
    e.frequency (a+b) = e.frequency a + e.frequency b :=
  congrArg Prod.snd (map_add e.stamp (0,a) (0,b))

theorem frequency_sub (a b : Test.Z n) :
    e.frequency (a-b) = e.frequency a - e.frequency b :=
  congrArg Prod.snd (map_sub e.stamp (0,a) (0,b))

theorem frequency_neg (a : Test.Z n) : e.frequency (-a) = -e.frequency a :=
  congrArg Prod.snd (map_neg e.stamp (0,a))

theorem send_pulse (a : Test.Z n) : e.send (pulse a) = pulse (e.frequency a) := by
  rw [pulse,pulse,map_sub,map_one,send_smul,map_add,send_atom,send_atom,stamp_pair,stamp_pair,
    frequency_neg,map_div₀,map_one,map_ofNat]

theorem freq_axis (o : Site n) (i : Bool) :
    e.frequency (basis o i) =
      signed e.flip (signed (e.rev i) (basis (e.site o) (e.dir i))) := by
  funext x
  obtain ⟨y,rfl⟩ := e.site.surjective x
  cases hv : e.rev i <;> cases hf : e.flip <;>
    simp [frequency,basis,pack,e.real,e.central_at,hv,hf,signed]

theorem send_basis (o : Site n) (i : Bool) :
    e.send (pulse (basis o i)) = pulse (basis (e.site o) (e.dir i)) := by
  rw [e.send_pulse,e.freq_axis]
  cases e.flip <;> cases e.rev i <;> simp [signed,pulse_neg]

theorem send_axis (j : ℕ) (o : Site n) (i : Bool) :
    e.send (axis j o i) = axis j (e.site o) (e.dir i) := by
  rw [axis,axis,e.send_smul,e.send_basis,e.scalar,map_inv₀,e.real]

theorem sum_axes {T : Type} [AddCommMonoid T] (σ : Equiv.Perm Bool) (f : Bool → T) :
    f (σ false) + f (σ true) = f false + f true := by
  simpa [Fintype.sum_bool,add_comm] using Equiv.sum_comp σ f

theorem send_marginal (j : ℕ) (o : Site n) :
    e.send (marginal j o) = marginal j (e.site o) := by
  rw [marginal,marginal,map_add,send_axis,send_axis]
  exact sum_axes e.dir (axis j (e.site o))

end Picture

end Coarse
end Plaquette
