module

public import Plaquette.HypFall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Keep only the first odd-even gap. This gives a scale-uniform sign margin after the two normalizations. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Theta
open Filter Topology Real
open Coarse.Choices
open scoped Classical

variable {u v w a b c t x y q s h d r p M N : ℝ} {j k l m : ℤ} {i n L : ℕ}


theorem exp_three (hx : x ≤ 1) : exp x ≤ 3 :=
  (exp_le_exp.mpr hx).trans (by linarith [Real.exp_one_lt_d9])

theorem raw_min (ht : 0 < t) (hu : t ≤ 1) :
    1/(6*t^2) ≤ raw t := by
  have hc := (cosh_le ht.le).trans (exp_three hu)
  rw [raw,div_le_div_iff₀ (by positivity) (mul_pos (by norm_num) (sq_pos_of_pos (sinh_pos_iff.mpr ht)))]
  have hh := pow_le_pow_left₀ (sinh_pos_iff.mpr ht).le (sinh_upper ht.le) 2
  nlinarith only [hh,mul_le_mul_of_nonneg_left hc
    (mul_nonneg (sq_nonneg t) (cosh_pos t).le)]

theorem slope_first (ht : 0 < t) (hq : t^2 ≤ q) (hu : q ≤ 1) :
    1/(18*t^2) ≤ slope t q 1 := by
  have hv : t ≤ 1 := by nlinarith
  have he : 1/3 ≤ exp (-q) := by
    rw [exp_neg,← one_div]; exact one_div_le_one_div_of_le (exp_pos _) (exp_three hu)
  rw [slope,mul_one,one_pow,mul_one,mul_one]
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul (raw_min ht hv) he (by norm_num) (raw_nonneg _))

theorem lose_exp (hq : 0 ≤ q) (hu : q ≤ 1) : q/4 ≤ 1 - exp (-(q/2)) := by
  rw [exp_neg,le_sub_comm,← one_div,div_le_iff₀ (exp_pos _)]
  have hp : 0 ≤ 1-q/4 := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp (q/2)) hp)
  nlinarith

theorem first_gap (ht : 0 < t) (hq : t^2 ≤ q) (hu : q ≤ 1) :
    q/(72*t^2) ≤ slope t q 1 - slope t q 2 := by
  have h₀ := (sq_nonneg t).trans hq
  have hh := mul_le_mul (slope_first ht hq hu) (lose_exp h₀ hu) (by positivity) (slope_nonneg ..)
  have hb := slope_step ht hq (by norm_num : (0:ℝ)<1)
  rw [one_add_one_eq_two] at hb
  rw [show q/(72*t^2) = 1/(18*t^2)*(q/4) by ring]
  linarith only [hh,hb]

end Theta
end Plaquette
