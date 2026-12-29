module

public import Plaquette.HypRatio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Quantitative decreasing alternating series after multiplication by the residual Gaussian. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Theta
open Filter Topology Real
open Coarse.Choices
open scoped Classical

variable {u v w a b c t x y q s h d r p M N : ℝ} {j k l m : ℤ} {i n L : ℕ}


def slope (t q x : ℝ) := raw (t*x) * x^2 * exp (-q*x^2)

theorem slope_nonneg (t q x : ℝ) : 0 ≤ slope t q x :=
  mul_nonneg (mul_nonneg (raw_nonneg _) (sq_nonneg _)) (exp_pos _).le

theorem slope_eq (t q x : ℝ) :
    slope t q x = (x/sinh (t*x))^2 / 2 * (cosh (t*x) * exp (-q*x^2)) := by
  rw [slope,raw,div_pow]; ring

theorem ratio_step (ht : 0 < t) (hx : 0 < x) :
    (x+1)/sinh (t*(x+1)) ≤ x/sinh (t*x) := by
  apply le_of_mul_le_mul_left _ ht
  rw [← mul_div_assoc,← mul_div_assoc,mul_add,mul_one]
  exact sinh_step (mul_pos ht hx) ht

theorem decay_step (ht : 0 < t) (hq : t^2 ≤ q) (hx : 0 < x) :
    cosh (t*(x+1)) * exp (-q*(x+1)^2) ≤ cosh (t*x) * exp (-q*x^2) * exp (-(q/2)) := by
  rw [mul_add,mul_one]
  refine (mul_le_mul_of_nonneg_right (cosh_step (mul_pos ht hx).le ht.le)
    (exp_pos _).le).trans ?_
  rw [mul_assoc,mul_assoc (cosh (t*x)) (exp (-q*x^2)),← exp_add,← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (by linarith only [hq,mul_le_mul_of_nonneg_right hq hx.le,mul_pos (sq_pos_of_pos ht) hx]))
      (cosh_pos _).le

theorem slope_step (ht : 0 < t) (hq : t^2 ≤ q) (hx : 0 < x) :
    slope t q (x+1) ≤ slope t q x * exp (-(q/2)) := by
  rw [slope_eq,slope_eq,mul_assoc _ (_*_)]
  have hp := sinh_pos_iff.mpr (show 0 < t*(x+1) by positivity)
  exact mul_le_mul (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (ratio_step ht hx) _) (by norm_num))
    (decay_step ht hq hx) (mul_pos (cosh_pos _) (exp_pos _)).le (by positivity)

theorem slope_mono (ht : 0 < t) (hq : t^2 ≤ q) (hx : 0 < x) :
    slope t q (x+1) ≤ slope t q x :=
  (slope_step ht hq hx).trans (mul_le_of_le_one_right (slope_nonneg ..)
    (exp_le_one_iff.mpr (by linarith [sq_nonneg t])))

end Theta
end Plaquette
