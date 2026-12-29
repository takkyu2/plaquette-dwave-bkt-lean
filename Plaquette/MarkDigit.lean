module

public import Plaquette.ChargeMarks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! An entire interpolation on the sign cube. Its matrix element has degree at most eight, independent of the number of selected edges. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Odd
open scoped symmDiff

open Net Tensor
variable {κ : Type} {n : ℕ} {p : κ → Site n → Bool} {f e : Bond n} {i j : κ}

variable (p f i j) (A : Finset (Bond n)) (w : LinkField n)
def poly : ℂ := ∏ e ∈ A, if changes p e f i j then 1-2*w e else 1

theorem symmetric_poly : poly p f i j A w = poly p f j i A w :=
  prod_congr rfl fun _ _ => by rw [symmetric_change]

theorem holo_poly : Differentiable ℂ (poly p f i j A) := by
  induction A using Finset.induction_on with
  | empty => unfold poly; simp
  | @insert e A he ih =>
    have hh : poly p f i j (insert e A) = fun w =>
        (if changes p e f i j then 1-2*w e else 1) * poly p f i j A w :=
      funext fun _ => prod_insert he
    rw [hh]
    apply Differentiable.fun_mul _ ih
    by_cases h : changes p e f i j
    · simp only [h,ite_true]
      exact (differentiable_const _).sub ((differentiable_apply e).const_mul _)
    simp only [h]; exact differentiable_const _

variable {p f i j A w}

theorem poly_range (h : Moves p f i j) (A : Finset (Bond n)) (w : LinkField n) :
    poly p f i j A w = poly p f i j (A ∩ near f) w := by
  refine (prod_subset inter_subset_left ?_).symm
  intro e he hn
  exact ite_eq_right fun hb => hn (mem_inter.mpr ⟨he,changes_near h hb⟩)

def price (R : ℝ) := (1+2*R)^8 + 1

theorem price_pos {R : ℝ} (h : 1 < R) : 0 < price R := by unfold price; positivity

theorem prod_bound {D : Type} {u v : D → ℝ} (s : Finset D)
    (h : ∀ i ∈ s, 0 ≤ u i) (k : ∀ i ∈ s, u i ≤ v i) :
    ∏ i ∈ s, u i ≤ ∏ i ∈ s, v i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi]
    have hb := h i (mem_insert_self ..)
    exact mul_le_mul (k i (mem_insert_self ..)) (ih (fun _ hj => h _ (mem_insert_of_mem hj))
      (fun _ hj => k _ (mem_insert_of_mem hj))) (prod_nonneg (fun _ hj => h _ (mem_insert_of_mem hj)))
      (hb.trans (k i (mem_insert_self ..)))

theorem poly_norm (h : Moves p f i j) {R : ℝ} (hr : 1 < R)
    (hw : ∀ e ∈ A, ‖w e‖ ≤ R) :
    ‖poly p f i j A w - 1‖ ≤ price R := by
  rw [poly_range h]
  refine (norm_sub_le ..).trans ?_
  rw [norm_one,poly,norm_prod,price]
  apply add_le_add_left
  calc
    _ ≤ ∏ _e ∈ A ∩ near f, (1+2*R) := by
      refine prod_bound _ (fun _ _ => norm_nonneg _) ?_
      intro e he
      split
      · refine (norm_sub_le ..).trans ?_
        rw [norm_one,norm_mul]
        norm_num
        linarith [hw e (mem_inter.mp he).1]
      rw [norm_one]
      linarith
    _ ≤ _ := by
      rw [prod_const]
      exact pow_le_pow_right₀ (by linarith) ((card_le_card inter_subset_right).trans (near_card f))

end Odd
end Plaquette
