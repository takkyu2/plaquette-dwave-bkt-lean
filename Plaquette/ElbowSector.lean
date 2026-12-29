module

public import Plaquette.ElbowTube
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Unmarked and shifted coefficient sums at any fixed electronic winding. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Elbow
open Filter Topology Harmonic Seed.Coat Coarse.Choices Polymer Veil Arbor
open scoped Classical
variable {n d D i : ℕ} {a b r t : ℝ} {x y : Site n} {e f : Bond n}
  {A B S T : Part n} {u v j : Current n}
variable {p q : Mark n} {P Q : Group n} {l : Form}
variable {F : Family n}

open Cable
variable {H : Errors n} {w : Winding}

def offset (H : Errors n) (u : Current n) (w : Winding) :=
  ∑' j, if closed j ∧ dir j = w then Arbor.mask H univ (j+u) else 0

def loop (H : Errors n) (w : Winding) := offset H 0 w

theorem offset_sum (h : Summable (H univ)) (u : Current n) (w : Winding) :
    HasSum (fun j => if closed j ∧ dir j = w then Arbor.mask H univ (j+u) else 0)
      (offset H u w) := by
  apply Summable.hasSum
  have hv := (Equiv.addRight u).summable_iff.mpr h
  refine Summable.of_norm_bounded hv.norm (fun j => ?_)
  change ‖if closed j ∧ dir j = w then Arbor.mask H univ (j+u) else 0‖ ≤ ‖H univ (j+u)‖
  rw [Arbor.mask]
  split_ifs <;> simp

theorem at_zero (ha : Big a) (hc : Costed a H) : loop H 0 = bulk a H := by
  simp only [loop,offset,add_zero]
  refine HasSum.tsum_eq ((bulk_sum ha hc.2.1).congr_fun fun j => ?_)
  simp only [legal]
  by_cases h : closed j ∧ dir j = 0
  · exact (ite_eq_left h).trans (ite_eq_left h).symm
  exact (ite_eq_right h).trans (ite_eq_right h).symm

theorem even_loop (ha : Big a) (hc : Costed a H) (w : Winding) :
    loop H (twice w) = exactSum a (packet (coat a H)) 0 0 w := by
  simp only [loop,offset,add_zero]
  simpa only [unmarked] using (Stem.open_sum ha hc 0 0 w).tsum_eq

theorem same_stains (l : Form) (P : Group n) (u : Current n) :
    stains (u+shift l P) = stains u := by
  ext e
  rw [stain_iff,stain_iff,Pi.add_apply,Int.even_add]
  simp [shift_even]

theorem as_poly (hs : ∀ X, Summable (F X univ)) (w : Winding) (t : ℝ) :
    loop (addPaths l F t) w = ∑ P ∈ (univ : Group n).powerset,
      t^P.card * offset (F (marks l P)) (shift l P) w := by
  refine HasSum.tsum_eq ?_
  refine (hasSum_sum (s:=(univ : Group n).powerset) (fun P _ =>
    (offset_sum (hs (marks l P)) (shift l P) w).mul_left (t^P.card))).congr_fun fun j => ?_
  simp only [Arbor.mask,addPaths,every,same_stains,add_zero]
  split_ifs <;> simp

end Elbow
end Plaquette
