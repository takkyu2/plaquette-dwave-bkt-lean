module

public import Plaquette.HypId
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The second difference identity holds for absolutely convergent sums at every integer translate. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Theta
open Filter Topology Real
open Coarse.Choices
open scoped Classical

variable {u v w a b c t x y q s h d r p M N : ℝ} {j k l m : ℤ} {i n L : ℕ}


theorem shift_sum (ht : 0 < t) (k : ℤ) : Summable (shift t k) := by
  refine .of_norm_bounded ((Harmonic.sum_shell ht).summable.mul_left
    (exp (t*(|(k:ℝ)|+1)^2))) ?_
  intro m
  rw [Real.norm_eq_abs,shift,abs_of_pos (exp_pos _),← exp_add,exp_le_exp]
  have hh : (k:ℝ)*m-(m:ℝ)^2 ≤ (|(k:ℝ)|+1)^2-|(m:ℝ)| := by
    have h := le_abs_self ((k:ℝ)*m)
    rw [abs_mul] at h
    have h₁ := sq_nonneg (|(k:ℝ)|+1-|(m:ℝ)|)
    nlinarith [sq_abs (m:ℝ)]
  linarith only [mul_le_mul_of_nonneg_left hh ht.le]

theorem half_sum (ht : 0 < t) (k : ℤ) : Summable (half t k) := by
  refine (shift_sum ht k).of_norm_bounded ?_
  intro m
  rw [half,Real.norm_eq_abs,abs_mul,sign_abs,one_mul,abs_of_pos (show 0 < shift t k m from exp_pos _)]

theorem ratio_sum (ht : 0 < t) (k : ℤ) : Summable (ratio t k) := by
  let q := min t 1
  have hq : 0 < q := lt_min ht zero_lt_one
  refine ((shift_sum ht (2*k)).mul_left (5/q^2)).of_norm_bounded ?_
  intro m
  rw [ratio,Real.norm_eq_abs,abs_mul,abs_of_pos (show 0 < shift t (2*k) m from exp_pos _)]
  exact mul_le_mul_of_nonneg_right ((jump_bound hq (min_le_right ..) (min_le_left ..) m).trans
    (mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) (neg_nonpos.mpr hq.le))))) (exp_pos _).le

theorem total_diff (ht : 0 < t) (k : ℤ) :
    total t (k+1) + total t (k-1) - 2*total t k = 2 := by
  have h₁ := (((ratio_sum ht (k+1)).hasSum.add (ratio_sum ht (k-1)).hasSum).sub
    ((ratio_sum ht k).hasSum.mul_left 2))
  have h₂ := (((half_sum ht (2*k+1)).hasSum.add (half_sum ht (2*k-1)).hasSum).add
    (hasSum_ite_eq (0:ℤ) (2:ℝ)))
  rw [half_cancel _ (show (2*k+1)%2=1 by omega),half_cancel _ (show (2*k-1)%2=1 by omega),
    zero_add,zero_add] at h₂
  exact h₁.unique (h₂.congr_fun (diff_ratio ht k))

end Theta
end Plaquette
