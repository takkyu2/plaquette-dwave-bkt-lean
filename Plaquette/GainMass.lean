module

public import Plaquette.GasPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A single positive multiplicative weight dominates the deletion coefficients for every possible blocked set. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Polymer
open scoped Classical

variable {α : Type} {G : Contact α} {A B D E U V : Finset α} {x y : α}
variable {d : α → ℝ} {w : α → ℂ}

variable [DecidableEq α] {p : α → ℝ}

def heap (G : Contact α) (d : α → ℝ) (A : Finset α) :=
  ‖piece G (opposite d) A A‖

@[simp] theorem heap_empty (G : Contact α) (d : α → ℝ) : heap G d ∅ = 1 := by simp [heap]

theorem heap_eq (h : Sparse G d D) (ha : A ⊆ D) (hb : A ⊆ B) :
    heap G d A = gain G d B A := by
  have he : piece G (opposite d) A A = piece G (opposite d) B A :=
    piece_congr (fun _ hx => iff_of_true hx (hb hx)) _ _
  rw [gain,← he]
  exact le_antisymm (h.bounds h.admissible ha ha) (Complex.re_le_norm _)

theorem Apart.heap (h : Apart G A B) (d : α → ℝ) :
    Polymer.heap G d (A∪B) = Polymer.heap G d A * Polymer.heap G d B := by
  rw [Polymer.heap,h.piece,norm_mul]
  rw [piece_congr (A:=A) (B:=A∪B) (D:=A) (fun _ hx => iff_of_true (mem_union_left _ hx) hx),
    piece_congr (A:=B) (B:=A∪B) (D:=B) (fun _ hx => iff_of_true (mem_union_right _ hx) hx)]
  rfl

theorem Sparse.gain_incr (h : Sparse G d D) (ha : A ⊆ D) (hb : B ⊆ D) (hx : x ∈ B) :
    gain G d (B.erase x) A ≤ gain G d B A := by
  rw [gain_delete ha hx]
  apply le_add_of_nonneg_right
  split
  · have hu : B∪hood G D x ⊆ D := union_subset hb (filter_subset ..)
    exact mul_nonneg (h.nonneg x (hb hx)) (add_nonneg (h.gain_pos ha hu)
      (h.gain_pos ((erase_subset _ _).trans ha) hu))
  exact le_rfl

theorem Sparse.gain_add (h : Sparse G d D) (ha : A ⊆ D) (hb : B ⊆ D) (hu : U ⊆ D) :
    gain G d B A ≤ gain G d (B∪U) A := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert x V hx ih =>
    rw [union_insert]
    have hv := (subset_insert x V).trans hu
    refine (ih hv).trans ?_
    by_cases he : x ∈ B∪V
    · rw [insert_eq_of_mem he]
    have hi := h.gain_incr ha (insert_subset (hu (mem_insert_self ..)) (union_subset hb hv))
      (mem_insert_self ..)
    rw [erase_insert he] at hi
    exact hi

theorem Sparse.uniform (h : Sparse G d D)
    (hp : ∀ x ∈ D, 1 ≤ p x) (hw : ∀ x ∈ D, p x * ‖w x‖ ≤ d x)
    (ha : A ⊆ D) (B : Finset α) :
    (∏ x ∈ A, p x)*‖piece G w B A‖ ≤ heap G d A := by
  have he : piece G w B A = piece G w (B∩D) A :=
    piece_congr (fun _ hx => by simp [ha hx]) _ _
  rw [he,heap_eq h ha (show A ⊆ (B∩D) ∪ A from subset_union_right)]
  exact (h.dominates hp hw ha inter_subset_right).trans (h.gain_add ha inter_subset_right ha)

theorem heap_total (h : Sparse G d D) (ha : A ⊆ D) :
    ∑ U ∈ A.powerset, heap G d U = ‖gas G (opposite d) A‖⁻¹ := by
  have he := piece_total G (opposite d) A A
  simp only [quotGas,sdiff_self,bot_eq_empty,gas_empty,one_div] at he
  refine le_antisymm ?_ ?_
  · refine (sum_congr rfl (fun U hu =>
      heap_eq h ((mem_powerset.mp hu).trans ha) (mem_powerset.mp hu))).trans_le ?_
    unfold gain
    rw [← Complex.re_sum,he,← norm_inv]
    exact Complex.re_le_norm _
  rw [← norm_inv,← he]
  refine (norm_sum_le ..).trans (le_of_eq (sum_congr rfl fun U hu => ?_))
  rw [heap,piece_congr (A:=U) (B:=A) (D:=U) (fun _ hx =>
    iff_of_true ((mem_powerset.mp hu) hx) hx)]

end Polymer
end Plaquette
