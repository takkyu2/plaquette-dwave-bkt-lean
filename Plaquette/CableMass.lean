module

public import Plaquette.Cable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The two finite differences collapse into one weighted sum. A marked row pays its mark once, irrespective of its length. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Cable
open Beads
variable {E I : Type} [DecidableEq E] [Fintype I] [DecidableEq I]
  {A D : Finset E} {S : Finset (E × I)} {e : E}
  {F : Finset (E × I) → ℂ} {G B : E → ℂ}
  {ε δ : ℝ}

theorem collapse (G B : E → ℂ) (F : Finset (E × I) → ℂ) (A : Finset E) :
    correction B (fun D => F (strip I D)) A =
      ∑ S ∈ (strip I A).powerset, fine G F S * ∏ e ∈ A, (row G S e - blank B S e) := by
  let f (S : Finset (E × I)) (D : Finset E) :=
    fine G F S * (∏ e ∈ D, row G S e) * ∏ e ∈ A \ D, blank B S e
  rw [correction,mob_congr (g:=fun D => ∑ S ∈ (strip I A).powerset, f S D)
    (fun D hd => filled G B F hd),mob_sum _ _ f]
  exact sum_congr rfl fun S _ => difference_prod A (row G S) (blank B S) (fine G F S)

omit [Fintype I] [DecidableEq I] in
theorem first_mark {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) (hw' : ∀ e, w e ≤ 1)
    (S : Finset (E × I)) :
    (∏ p ∈ S, w p.1) ≤ ∏ e ∈ trace S, w e := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [trace]
  | @insert p S hp ih =>
    rw [prod_insert hp,trace,image_insert]
    by_cases h : p.1 ∈ S.image Prod.fst
    · rw [insert_eq_of_mem h]
      exact (mul_le_of_le_one_left (prod_nonneg fun _ _ => hw _) (hw' _)).trans ih
    rw [prod_insert h]
    exact mul_le_mul_of_nonneg_left ih (hw _)

theorem row_le (h : ∀ e, ‖G e‖ ≤ 1) (S : Finset (E × I)) (e : E) : ‖row G S e‖ ≤ 1 := by
  rw [row,norm_prod]
  refine le_trans (Polymer.prod_cost (g:=fun _ => 1) (fun _ _ => norm_nonneg _) ?_) (by simp)
  intro i _
  split
  · rw [norm_one]
  exact h _

theorem mixture (h : ∀ e, ‖G e‖ ≤ 1) {w : E → ℝ}
    (hw : ∀ e, 0 ≤ w e) (hw' : ∀ e, w e ≤ 1)
    (hb : ∀ e, ‖G e ^ Fintype.card I - B e‖ ≤ w e)
    (hs : S ⊆ strip I A) :
    (∏ p ∈ S, w p.1) * (∏ e ∈ A, ‖row G S e - blank B S e‖) ≤ ∏ e ∈ A, w e := by
  refine le_trans (mul_le_mul_of_nonneg_right (first_mark hw hw' S)
    (prod_nonneg fun _ _ => norm_nonneg _)) ?_
  have he : (∏ e ∈ trace S, w e) = ∏ e ∈ A, if e ∈ trace S then w e else 1 := by
    rw [← prod_filter,filter_mem_eq_inter,inter_eq_right.mpr (trace_sub.mpr hs)]
  rw [he,← prod_mul_distrib]
  refine Polymer.prod_cost (fun e _ => mul_nonneg ?_ (norm_nonneg _)) (fun e _ => ?_)
  · split
    · exact hw e
    exact zero_le_one
  by_cases ht : e ∈ trace S
  · rw [blank,ite_eq_left ht,ite_eq_left ht,sub_zero]
    exact mul_le_of_le_one_right (hw e) (row_le h _ _)
  rw [blank,ite_eq_right ht,ite_eq_right ht,one_mul,row_full G ht]
  exact hb e

end Cable
end Plaquette
