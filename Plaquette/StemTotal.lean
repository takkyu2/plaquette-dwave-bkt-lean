module

public import Plaquette.StemModel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Take the winding-zero projection coefficient by coefficient in the finite marked polynomial. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Stem
open Filter Topology Harmonic Seed.Coat Coarse.Choices Polymer Veil Arbor
open scoped Classical
variable {n d D L i : ℕ} {a b r t : ℝ} {x y : Site n} {e f : Bond n}
  {F H : Errors n} {A B S T : Part n} {u v j : Current n}

variable {p q : Mark n} {P Q : Group n}

open Beads

theorem abs_roll {r : ℕ} {g : Finset (Bond n × Fin (r+1)) → Freq (Bond n × Fin (r+1)) → ℝ}
    {H : (Bond n × Fin (r+1) → ℂ) → ℂ}
    (h : Laurent H (fun j => (g (Cable.strip (Fin (r+1)) univ) j:ℂ))) :
    Summable (roll g univ) := by
  have hs := (h 0).summable
  simp only [Harmonic.phase,Pi.zero_apply,zero_mul,sum_const_zero,Complex.exp_zero,one_mul] at hs
  have hi : Function.Injective (spread (n:=n) (Fin (r+1))) :=
    fun _ _ he => congrArg Track.record he
  exact (Complex.summable_ofReal.mp hs).comp_injective hi

def offset (F : Errors n) (u : Current n) :=
  ∑' j, if legal j then Arbor.mask F univ (j+u) else 0

theorem offset_sum (h : Summable (F univ)) (u : Current n) :
    HasSum (fun j => if legal j then Arbor.mask F univ (j+u) else 0) (offset F u) := by
  apply Summable.hasSum
  have hv := (Equiv.addRight u).summable_iff.mpr h
  refine Summable.of_norm_bounded hv.norm (fun j => ?_)
  change ‖if legal j then Arbor.mask F univ (j+u) else 0‖ ≤ ‖F univ (j+u)‖
  rw [Arbor.mask]
  split_ifs <;> simp

theorem same_stains (D : ℕ) (P : Group n) (u : Current n) :
    stains (u+shift D P) = stains u := by
  ext e
  rw [stain_iff,stain_iff,Pi.add_apply,Int.even_add]
  simp [shift_even]

theorem as_poly (h : Summable (F univ)) (ha : Big a)
    (hc : Costed a (addPaths D F t)) :
    bulk a (addPaths D F t) = ∑ P ∈ (univ : Group n).powerset,
      t^P.card * offset F (shift D P) := by
  refine (bulk_sum ha hc.2.1).unique ?_
  refine (hasSum_sum (s:=(univ : Group n).powerset) (fun P _ =>
    (offset_sum h (shift D P)).mul_left (t^P.card))).congr_fun fun j => ?_
  simp only [Arbor.mask,addPaths,every,same_stains]
  split_ifs <;> simp

end Stem
end Plaquette
