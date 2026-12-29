module

public import Plaquette.AntiPiece
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Exact-support majorization with a separate amplification factor on each occupied vertex. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Polymer
open scoped Classical

variable {α : Type} {G : Contact α} {A B D E U V : Finset α} {x y : α}
variable {d : α → ℝ} {w : α → ℂ}

variable [DecidableEq α] {p : α → ℝ}

theorem comparison_step {a b q s : ℂ} {t r d u v z : ℝ}
    (ht : 1 ≤ t) (hr : 0 ≤ r) (hd : t*‖q‖ ≤ d)
    (he : r*‖s‖ ≤ v) :
    t*r*‖a-q*(b+s)‖ - (z+d*(u+v)) ≤
      (t*r*‖a‖-z)+d*max (t*r*‖b‖-u) 0 := by
  have hp := zero_le_one.trans ht
  have hn := (mul_nonneg hp (norm_nonneg _)).trans hd
  have ha := (norm_sub_le a (q*(b+s))).trans
    (add_le_add le_rfl (show ‖q*(b+s)‖ ≤ ‖q‖*(‖b‖+‖s‖) by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_add_le ..) (norm_nonneg _)))
  have hb := mul_le_mul_of_nonneg_right ht (mul_nonneg hr (norm_nonneg b))
  linarith only [mul_le_mul_of_nonneg_left ha (mul_nonneg hp hr),
    mul_le_mul_of_nonneg_right hd (mul_nonneg hr (add_nonneg (norm_nonneg b) (norm_nonneg s))),
    mul_le_mul_of_nonneg_left hb hn,mul_le_mul_of_nonneg_left he hn,
    mul_le_mul_of_nonneg_left (le_max_left (t*r*‖b‖-u) 0) hn]

theorem Sparse.dominates (h : Sparse G d D)
    (hp : ∀ x ∈ D, 1 ≤ p x) (hw : ∀ x ∈ D, p x * ‖w x‖ ≤ d x)
    (ha : A ⊆ D) (hb : B ⊆ D) :
    (∏ x ∈ A, p x)*‖piece G w B A‖ ≤ gain G d B A := by
  have hh : ∀ x ∈ D, ‖w x‖ ≤ d x := fun x hx =>
    (le_mul_of_one_le_left (norm_nonneg _) (hp x hx)).trans (hw x hx)
  induction A using Finset.strongInductionOn generalizing B with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with he|he
    · simp [he]
    refine sub_nonpos.mp (h.compare (L:=fun V =>
      (∏ x ∈ A, p x)*‖piece G w V A‖ - gain G d V A)
      (by simp [gain,h.unblocked h.admissible ha he,h.unblocked hh ha he])
      (fun V hv x hx => ?_) hb)
    rw [piece_delete ha hx,gain_delete ha hx]
    have hn := h.nonneg x (hv hx)
    by_cases hxa : x ∈ A
    · rw [ite_eq_left hxa,ite_eq_left hxa,← mul_prod_erase _ p hxa]
      refine comparison_step (hp x (hv hx)) (prod_nonneg fun y hy =>
        zero_le_one.trans (hp y (ha (mem_erase.mp hy).2))) (hw x (hv hx)) ?_
      exact ih _ (erase_ssubset hxa) ((erase_subset _ _).trans ha)
        (union_subset hv (filter_subset ..))
    rw [ite_eq_right hxa,ite_eq_right hxa,add_zero,sub_zero]
    exact le_add_of_nonneg_right (mul_nonneg hn (le_max_right ..))

theorem Sparse.bounds (h : Sparse G d D) (hw : ∀ x ∈ D, ‖w x‖ ≤ d x)
    (ha : A ⊆ D) (hb : B ⊆ D) : ‖piece G w B A‖ ≤ gain G d B A := by
  simpa only [prod_const_one,one_mul] using h.dominates (p:=fun _ => 1)
    (fun _ _ => le_rfl) (by simpa only [one_mul]) ha hb

end Polymer
end Plaquette
