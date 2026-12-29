module

public import Plaquette.Forbidden
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The real parts of the deletion coefficients at negative activities give the positive majorant. This follows from comparison without any infinite expansion. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Polymer
open scoped Classical

variable {α : Type} {G : Contact α} {A B D E U V : Finset α} {x y : α}
variable {d : α → ℝ} {w : α → ℂ}

variable [DecidableEq α]

def opposite (d : α → ℝ) := fun x => -(d x:ℂ)
def gain (G : Contact α) (d : α → ℝ) (B A : Finset α) :=
  (piece G (opposite d) B A).re

omit [DecidableEq α] in
theorem Sparse.admissible (h : Sparse G d D) : ∀ x ∈ D, ‖opposite d x‖ ≤ d x := by
  intro x hx
  rw [opposite,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (h.nonneg x hx)]

@[simp] theorem gain_empty (G : Contact α) (d : α → ℝ) (B : Finset α) :
    gain G d B ∅ = 1 := by simp [gain]

theorem gain_delete (hA : A ⊆ D) (hx : x ∈ B) (G : Contact α) (d : α → ℝ) :
    gain G d B A = gain G d (B.erase x) A +
      if x ∈ A then d x * (gain G d (B ∪ hood G D x) A +
        gain G d (B ∪ hood G D x) (A.erase x)) else 0 := by
  unfold gain
  rw [piece_delete hA hx]
  by_cases hy : x ∈ A <;> simp [opposite,hy]


theorem Sparse.gain_pos (h : Sparse G d D) (ha : A ⊆ D) (hb : B ⊆ D) :
    0 ≤ gain G d B A := by
  induction A using Finset.strongInductionOn generalizing B with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with he|he
    · rw [he,gain_empty]; exact zero_le_one
    refine neg_nonpos.mp (h.compare (L:=fun V => -gain G d V A)
      (by simp only [gain,h.unblocked h.admissible ha he]; simp)
      (fun V hv x hx => ?_) hb)
    rw [gain_delete ha hx]
    have hp := h.nonneg x (hv hx)
    by_cases hxa : x ∈ A
    · rw [ite_eq_left hxa]
      have ht := ih (A.erase x) (erase_ssubset hxa) (erase_subset _ _ |>.trans ha)
        (union_subset hv (show hood G D x ⊆ D from filter_subset ..))
      linarith only [mul_le_mul_of_nonneg_left ht hp,
        mul_le_mul_of_nonneg_left (le_max_left (-gain G d (V∪hood G D x) A) 0) hp]
    rw [ite_eq_right hxa,add_zero]
    exact le_add_of_nonneg_right (mul_nonneg hp (le_max_right ..))

end Polymer
end Plaquette
