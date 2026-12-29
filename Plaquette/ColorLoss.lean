module

public import Plaquette.Trigger
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! An arbitrary complex interpolation on the selected edges costs only the odd-cell projections in quadratic form order. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Odd
open scoped symmDiff

open Tensor NormedSpace Net
open scoped Matrix.Norms.Operator
variable {κ : Type} {n : ℕ}

namespace Board
variable (C : Board κ n) (s A : Finset (Bond n)) (w : LinkField n)

def loss (f : Bond n) := C.on s f - real (C.tint s A f w)

theorem loss_entry (f : Bond n) (i j : κ) :
    C.loss s A w f i j = -(poly C.p f i j A w - 1).re * C.on s f i j := by
  simp [loss,tint,real]; ring

theorem loss_lit (f : Bond n) (i j : κ) (h : C.loss s A w f i j ≠ 0) :
    lit C.p (A ∩ near f) i = true ∧ lit C.p (A ∩ near f) j = true := by
  rw [loss_entry] at h
  have hm := C.on_hop s f i j (right_ne_zero_of_mul h)
  have hp : poly C.p f i j A w ≠ 1 := by intro he; simp [he] at h
  rw [poly_range hm] at hp
  obtain ⟨e,he,ht⟩ := exists_ne_one_of_prod_ne_one hp
  have hc : changes C.p e f i j = true := by by_contra hn; exact ht (ite_eq_right hn)
  have ha := active hm hc
  exact ⟨decide_eq_true ⟨e,he,ha.1⟩,decide_eq_true ⟨e,he,ha.2⟩⟩

variable [Fintype κ] [DecidableEq κ]
theorem trapped (f : Bond n) :
    let Y := event (lit C.p (A ∩ near f))
    Yᵀ * C.loss s A w f * Y = C.loss s A w f := by
  intro Y
  ext i j
  rw [show Yᵀ = Y from (event_proj _).symm.eq]
  unfold Y event
  rw [mul_diagonal,diagonal_mul]
  by_cases h : C.loss s A w f i j = 0
  · simp [h]
  have hh := C.loss_lit s A w f i j h
  simp [hh,test]

variable {A w} {R b : ℝ}

omit [DecidableEq κ] in
theorem loss_bound (f : Bond n) (hb : Bound (C.on s f) b) (hr : 1 < R)
    (hw : ∀ e ∈ A, ‖w e‖ ≤ R) :
    Bound (C.loss s A w f) (price R * b) := by
  have hu (i j : κ) : |C.loss s A w f i j| ≤ price R * |C.on s f i j| := by
    rw [loss_entry,abs_mul,abs_neg]
    by_cases h : C.on s f i j = 0
    · simp [h]
    exact mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm _).trans
      (poly_norm (C.on_hop s f i j h) hr hw)) (abs_nonneg _)
  constructor
  · intro i
    refine (sum_le_sum (fun j _ => hu i j)).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hb.1 i) (price_pos hr).le
  intro j
  refine (sum_le_sum (fun i _ => hu i j)).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hb.2 j) (price_pos hr).le

theorem loss_cost (hb : ∀ f, Bound (C.on s f) b) (hb' : 0 ≤ b)
    (hr : 1 < R) (hw : ∀ e ∈ A, ‖w e‖ ≤ R) (x : κ → ℝ) :
    x ⬝ᵥ ((C.base s - real (C.dressed s A w)) *ᵥ x) ≤
      (8 * price R * b) * ∑ e ∈ A, pairCost C.p x e := by
  have he : C.base s - real (C.dressed s A w) = ∑ f, C.loss s A w f := by
    rw [base,dressed,real_add,real_lift,real_sum,add_sub_add_left_eq_sub,← sum_sub_distrib]
    rfl
  rw [he,sum_mulVec,dotProduct_sum]
  have hh := mul_nonneg (price_pos hr).le hb'
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (pair_total C.p x A) hh).trans_eq (by ring))
  rw [Finset.mul_sum]
  refine sum_le_sum fun f _ => ?_
  have ht := (C.loss_bound s f (hb f) hr hw).between (event (lit C.p (A ∩ near f))) x
  rw [C.trapped,(event_proj _).square] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left (lit_le _ _ _) hh)

end Board
end Odd
end Plaquette
