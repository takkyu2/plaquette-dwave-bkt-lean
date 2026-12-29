module

public import Plaquette.JumpStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A global two-sided Taylor bound for the integer Gaussian, uniform even in the unbounded current index. -/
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


theorem tangent (x y : ℝ) : (y-x)*exp x ≤ exp y - exp x := by
  have hh := mul_le_mul_of_nonneg_right (add_one_le_exp (y-x)) (exp_pos x).le
  rw [← exp_add,sub_add_cancel] at hh
  linarith

theorem remainder_bound (hx : x ≤ z) (hy : y ≤ z) :
    |exp y - exp x - (y-x)*exp x| ≤ (y-x)^2 * exp z := by
  rw [abs_of_nonneg (sub_nonneg.mpr (tangent x y))]
  have h₁ : exp y-exp x-(y-x)*exp x ≤ (y-x)*(exp y-exp x) := by
    linarith only [tangent y x]
  apply h₁.trans
  rw [sq,mul_assoc]
  rcases le_total x y with h|h
  · refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr h)
    apply le_trans _ (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hy) (sub_nonneg.mpr h))
    linarith only [tangent y x]
  exact mul_le_mul_of_nonpos_left
    ((mul_le_mul_of_nonpos_left (exp_le_exp.mpr hx) (sub_nonpos.mpr h)).trans (tangent x y))
    (sub_nonpos.mpr h)

theorem bell_taylor (hq : 0 < q) (ht : q ≤ t) (hu : q ≤ t-u) (k : ℤ) :
    |bell (t-u) k - bell t k - u*((k:ℝ)^2*bell t k)| ≤ u^2 * (2/q^2) := by
  have hh := remainder_bound
    (mul_le_mul_of_nonneg_right (neg_le_neg ht) (sq_nonneg (k:ℝ)))
    (mul_le_mul_of_nonneg_right (neg_le_neg hu) (sq_nonneg (k:ℝ)))
  rw [show -(t-u)*(k:ℝ)^2- -t*(k:ℝ)^2 = u*(k:ℝ)^2 by ring,mul_assoc u] at hh
  refine hh.trans ?_
  rw [mul_pow,mul_assoc,neg_mul,exp_neg,← div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [div_le_div_iff₀ (exp_pos _) (by positivity)]
  have he := pow_div_factorial_le_exp (q*(k:ℝ)^2) (by positivity) 2
  norm_num [Nat.factorial] at he
  linarith only [he]

def trunc (q u : ℝ) (n : ℕ) := u^2*(2/q^2) + |u| * (shrink q n * mass q)

theorem step_taylor (hq : 0 < q) (hv : q ≤ 1) (ht : q ≤ t)
    (hu : q ≤ t-u) (n : ℕ) (k : ℤ) :
    |bell (t-u) k - (bell t k + u*con n (step n t) (bell t) k)| ≤ trunc q u n := by
  have hh := mul_le_mul_of_nonneg_left (step_error hq hv ht n k) (abs_nonneg u)
  rw [← abs_mul] at hh
  refine le_trans (le_of_eq ?_) ((abs_add_le ..).trans (add_le_add (bell_taylor hq ht hu k) hh))
  congr 1;ring

end Theta
end Plaquette
