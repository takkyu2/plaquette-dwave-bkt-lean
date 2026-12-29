module

public import Plaquette.SeedSign
public import Plaquette.WindTail
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Hyperbolic form of the logarithmic derivative of a discrete Gaussian, including explicit exponential decay. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Theta
open Filter Topology Real
open Coarse.Choices
open scoped Classical

variable {u v w a b c t x y q s h d r p M N : ℝ} {j k l m : ℤ} {i n L : ℕ}


def signAt (m : ℤ) : ℝ := if m%2 = 0 then -1 else 1
def raw (x : ℝ) := cosh x / (2*(sinh x)^2)
def jump (t : ℝ) (m : ℤ) := signAt m * raw (t*m)
def bell (t : ℝ) (m : ℤ) := exp (-t * (m:ℝ)^2)

theorem sign_abs (m : ℤ) : |signAt m| = 1 := by unfold signAt;split <;> norm_num

theorem sign_swap (h : j % 2 + k % 2 = 1) : signAt j = -signAt k := by
  unfold signAt
  split <;> split <;> norm_num
  all_goals omega

theorem jump_zero (t : ℝ) : jump t 0 = 0 := by simp [jump,raw]

theorem jump_neg (t : ℝ) (m : ℤ) : jump t (-m) = jump t m := by
  simp [jump,signAt,raw,show (-m)%2 = m%2 by omega]

theorem raw_nonneg (x : ℝ) : 0 ≤ raw x :=
  div_nonneg (cosh_pos _).le (by positivity)

theorem jump_abs (t : ℝ) (m : ℤ) : |jump t m| = raw (t * |(m:ℝ)|) := by
  rw [jump,abs_mul,sign_abs,one_mul,abs_of_nonneg (raw_nonneg _)]
  rcases le_total 0 (m:ℝ) with h|h
  · rw [abs_of_nonneg h]
  simp [abs_of_nonpos h,raw]

theorem cosh_le (hx : 0 ≤ x) : cosh x ≤ exp x := by
  rw [cosh_eq]
  linarith [Real.exp_le_exp.mpr (neg_le_self hx)]

theorem sinh_lower (hx : 0 < x) :
    x/(1+2*x) * exp x ≤ sinh x := by
  have h : exp (-x) * (1+2*x) ≤ exp x := by
    rw [show exp x = exp (-x) * exp (2*x) by rw [← exp_add];congr 1;ring]
    exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (2*x)]) (exp_pos _).le
  rw [sinh_eq,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [h]

theorem raw_le (hq : 0 < q) (hq' : q ≤ 1) (hx : q ≤ x) :
    raw x ≤ 5/q^2 * exp (-x) := by
  have h := hq.trans_le hx
  have ht : q/3 * exp x ≤ sinh x := by
    refine le_trans ?_ (sinh_lower h)
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  rw [raw,exp_neg,div_le_iff₀ (mul_pos (by norm_num) (sq_pos_of_pos (sinh_pos_iff.mpr h)))]
  refine (cosh_le h.le).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht 2) (by norm_num : (0:ℝ)≤2))
    (by positivity : 0 ≤ 5/q^2*(exp x)⁻¹)))
  field_simp
  norm_num

theorem jump_bound (hq : 0 < q) (hq' : q ≤ 1) (ht : q ≤ t) (m : ℤ) :
    |jump t m| ≤ 5/q^2 * exp (|(m:ℝ)| * (-q)) := by
  by_cases he : m = 0
  · rw [he,jump_zero,abs_zero]; positivity
  have hm : 1 ≤ |(m:ℝ)| := by exact_mod_cast (show 1 ≤ |m| from Int.add_one_le_iff.mpr (abs_pos.mpr he))
  rw [jump_abs]
  exact (raw_le hq hq' (ht.trans (le_mul_of_one_le_right (hq.trans_le ht).le hm))).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith [abs_nonneg (m:ℝ)])) (by positivity))

end Theta
end Plaquette
