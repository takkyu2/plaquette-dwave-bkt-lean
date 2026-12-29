module

public import Plaquette.WaveBand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A lower bound on the diagonal moment for any truncated logarithmic derivative, with no infinite cancellation estimate. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Theta
open Filter Topology Real
open Coarse.Choices
open scoped Classical

variable {u v w a b c t x y q s h d r p M N : ℝ} {j k l m : ℤ} {i n L : ℕ}


theorem signal_bound (ht : 0 < t) (hq : t^2 ≤ q) (hu : q ≤ 1) (n : ℕ) :
    q/(36*t^2) ≤ ∑ i ∈ band (2*(n+1)), signal t q i := by
  induction n with
  | zero =>
    rw [sign_step]
    have h₀ : band 0 = {0} := by simp [band]
    norm_num [h₀,show signal t q 0 = 0 by simp [signal,jump_zero]]
    rw [show q/(36*t^2) = 2*(q/(72*t^2)) by ring]
    exact mul_le_mul_of_nonneg_left (first_gap ht hq hu) (by norm_num)
  | succ n ih =>
    rw [sign_step]
    have hh := slope_mono ht hq (by positivity : 0 < 2*((n+1:ℕ):ℝ)+1)
    linarith only [hh,ih]

theorem jump_slope (s y t : ℝ) (n : ℕ) :
    Seed.slopeSum s y (band n) (jump t) =
      (∑ i ∈ band n, signal t (y/(2*s^2)) i)/(2*s^2) := by
  rw [Seed.slopeSum,sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [signal,Seed.gaussian,bell,← neg_div,div_mul_eq_mul_div]

theorem jump_gain (ha : Big a) (ht : 0 < t) (hw : t ≤ 1/a^2)
    (hs : s ∈ Set.Icc a (2*a)) (hy : y ∈ Set.Icc (1/2:ℝ) 1) (n : ℕ) :
    1/10000 ≤ Seed.slopeSum s y (band (2*(n+1))) (jump t) := by
  have hp := ha.pos
  have hv := hp.trans_le hs.1
  have h₁ : 1/(16*a^2) ≤ y/(2*s^2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [pow_le_pow_left₀ hv.le hs.2 2,mul_le_mul_of_nonneg_right hy.1 (sq_nonneg a)]
  have h₂ : t^2 ≤ y/(2*s^2) := by
    refine (pow_le_pow_left₀ ht.le hw 2).trans (le_trans ?_ h₁)
    rw [div_pow,one_pow,one_div_le_one_div (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (show 16 ≤ a^2 by nlinarith [ha.base]) (sq_nonneg a)]
  have h₃ : y/(2*s^2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith [hy.2,hs.1,ha.two]
  rw [jump_slope,le_div_iff₀ (by positivity)]
  refine le_trans ?_ (signal_bound ht h₂ h₃ n)
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ h₁
  have hu : s^2*t^2 ≤ 4/a^2 := by
    refine (mul_le_mul (pow_le_pow_left₀ hv.le hs.2 2)
      (pow_le_pow_left₀ ht.le hw 2) (sq_nonneg _) (sq_nonneg _)).trans_eq ?_
    field_simp;ring
  rw [show 1/(16*a^2) = 4/a^2/64 by ring]
  linarith only [hu,mul_nonneg (sq_nonneg s) (sq_nonneg t)]

end Theta
end Plaquette
