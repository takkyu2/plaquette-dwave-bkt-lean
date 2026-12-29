module

public import Plaquette.BellBill
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Test a finite convolution in the weighted norm, including second derivatives and pointwise errors. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Theta
open Filter Topology Real
open Coarse.Choices
open scoped Classical

variable {u v w a b c t x y q s h d r p M N : ℝ} {j k l m : ℤ} {i n L : ℕ}

variable {f g F G : ℤ → ℝ} {S : Set ℝ} {A B : ℝ → ℤ → ℝ} {z : ℝ}


theorem test_bound (hd : 0 ≤ d) (n : ℕ) (f : ℤ → ℝ)
    (hg : ∀ k, |g k| ≤ M) :
    |∑ k ∈ band n, f k * g k| ≤ price d n f * M := by
  refine (abs_sum_le_sum_abs ..).trans ?_
  rw [price,sum_mul]
  refine sum_le_sum fun k _ => ?_
  rw [abs_mul]
  exact mul_le_mul (le_mul_of_one_le_right (abs_nonneg _) (toll_one hd k))
    (hg k) (abs_nonneg _) (mul_nonneg (abs_nonneg _) (toll_pos ..).le)

theorem act_bound (hd : 0 ≤ d) (n : ℕ) (f : ℤ → ℝ)
    (hg : ∀ k, |g k| ≤ M) (k : ℤ) :
    |con n f g k| ≤ price d n f * M :=
  test_bound hd n f (g:=fun m => g (k-m)) (fun _ => hg _)

theorem slope_price (hd : 0 ≤ d) (hs : 0 < s) (hy : 1/2 ≤ y) (n : ℕ) (f : ℤ → ℝ) :
    |Seed.slopeSum s y (band n) f| ≤ price d n f * 2 := by
  have h₀ : ∀ k : ℤ, |(k:ℝ)^2 * Seed.gaussian s y k/(2*s^2)| ≤ 2 := by
    intro k
    have hp : 0 < y := by linarith
    have he := Real.add_one_le_exp (y*k^2/(2*s^2))
    rw [Seed.gaussian,neg_mul,neg_div,exp_neg,← div_eq_mul_inv,abs_of_nonneg (by positivity)]
    rw [div_le_iff₀ (by positivity),div_le_iff₀ (by positivity)]
    have ht := mul_le_mul_of_nonneg_right he (by positivity : (0:ℝ) ≤ 2*(2*s^2))
    refine le_trans ?_ (ht.trans_eq (mul_comm ..))
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hy (sq_nonneg (k:ℝ))]
  refine le_trans (le_of_eq ?_) (test_bound hd n f h₀)
  congr 1
  exact sum_congr rfl fun _ _ => by ring

end Theta
end Plaquette
