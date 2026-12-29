module

public import Plaquette.LightApprox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! An even polynomial majorant for the positive channel, paired with its staggered translate. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crystal
namespace Light
open Filter Topology Real

def scale (x : ℝ) := √(1-x)
def window (x : ℝ) := (1+x)/2
def weight (x : ℝ) := window x/scale x
def heat (x : ℝ) := (1-x)⁻¹
def plus (x : ℝ) := weight x * (1+x)
def minus (x : ℝ) := weight x * (1-x)

theorem weight_nn {x : ℝ} (h : |x| ≤ 1) : 0 ≤ weight x :=
  div_nonneg (div_nonneg (by linarith [(abs_le.mp h).1]) (by norm_num)) (sqrt_nonneg _)

theorem scale_sq {x : ℝ} (h : |x| ≤ 1) : scale x ^ 2 = 1-x :=
  sq_sqrt (sub_nonneg.mpr (abs_le.mp h).2)

theorem scale_zero {x : ℝ} (h : |x| ≤ 1) : scale x = 0 ↔ x = 1 := by
  constructor
  · intro he
    have ht := scale_sq h
    rw [he] at ht; linarith
  rintro rfl
  simp [scale]

def price (n : ℕ) (x : ℝ) := (1+x)^2/2 * green (2*n) x + u (2*n)/2 * x^(2*n)

theorem green_pair (n : ℕ) (x : ℝ) :
    green (2*(n+1)) x = green (2*n) x + u (2*n)*x^(2*n) + u (2*n+1)*x^(2*n+1) := by
  rw [Nat.mul_add,mul_one,green_step (2*n+1),green_step]

theorem price_pair (m : ℕ) (x : ℝ) :
    price (m+1) x + price (m+1) (-x) =
      price m x + price m (-x) + 2*toll m*x^(2*(m+1)) := by
  have hn : (-x)^(2*m) = x^(2*m) := Even.neg_pow (even_two_mul m) _
  have hs : (-x)^(2*(m+1)) = x^(2*(m+1)) := Even.neg_pow (even_two_mul _) _
  simp only [price,green_pair,hs,pow_succ _ (2*m),hn,toll]
  rw [Nat.mul_add,mul_one,pow_add]
  ring

theorem price_zero (x : ℝ) : price 0 x = 1/2 := by simp [price,green]

theorem cap_plus (m : ℕ) {x : ℝ} (h : |x| ≤ 1) :
    plus x ≤ price m x + 4*u (2*m)*heat x := by
  have hu := u_pos (2*m)
  have he : 0 ≤ u (2*m)/2*x^(2*m) := mul_nonneg (by positivity) ((even_two_mul m).pow_nonneg _)
  rcases (abs_le.mp h).2.eq_or_lt with h'|h'
  · subst x
    have hg : 0 ≤ green (2*m) 1 :=
      sum_nonneg fun i _ => mul_nonneg (u_pos _).le (by positivity)
    simp only [plus,weight,scale,heat,price,sub_self,sqrt_zero,div_zero,inv_zero,
      zero_mul,mul_zero,add_zero]
    positivity
  have hs : 0 < scale x := sqrt_pos.mpr (by linarith)
  have hh := (abs_le.mp (green_error (2*m) h)).1
  have hk : (1+x)^2 ≤ 4 := by nlinarith [(abs_le.mp h).1]
  have hl : scale x ≤ (1-x)*green (2*m) x + 2*u (2*m) := by
    unfold scale;linarith only [hh]
  have ha : plus x * (1-x) = (1+x)^2/2 * scale x := by
    rw [plus,weight,window,← scale_sq h]
    field_simp
  apply le_of_mul_le_mul_right _ (sub_pos.mpr h')
  rw [ha,price,heat,add_mul,mul_assoc (4*u (2*m)),inv_mul_cancel₀ (sub_pos.mpr h').ne',mul_one]
  linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ (1+x)^2/2 by positivity),
    mul_le_mul_of_nonneg_right hk hu.le,mul_nonneg he (sub_pos.mpr h').le]


end Light
end Crystal
end Plaquette
