module

public import Plaquette.WidthPath
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The Gaussian with parameter six is within half an exponential norm of the convolution unit. -/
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


def cold (n : ℕ) := cut n (fun k => point k - bell 6 k)

theorem cold_small (n : ℕ) : Small n (cold n) := by
  apply cut_small
  intro k
  simp [bell,point]

theorem unit_le (hk : k ≠ 0) : 1 ≤ |(k:ℝ)| := by
  exact_mod_cast (show 1 ≤ |k| from Int.add_one_le_iff.mpr (abs_pos.mpr hk))

theorem abs_sq_le (k : ℤ) : |(k:ℝ)| ≤ (k:ℝ)^2 := by
  by_cases he : k = 0
  · simp [he]
  nlinarith [unit_le he,sq_abs (k:ℝ)]

theorem cold_error (n : ℕ) (k : ℤ) :
    |point k - bell 6 k - cold n k| ≤ exp (-(n:ℝ)) := by
  by_cases hk : k ∈ band n
  · rw [cold,cut,ite_eq_left hk,sub_self,abs_zero]; exact (exp_pos _).le
  have hm : (n:ℝ) ≤ |(k:ℝ)| := by exact_mod_cast (not_le.mp (mt mem_band.mpr hk)).le
  have hp : k ≠ 0 := by rintro rfl;exact hk (zero_band _)
  rw [cold,cut,ite_eq_right hk,point,ite_eq_right hp,zero_sub,sub_zero,abs_neg,
    abs_of_nonneg (bell_nonneg ..),bell,exp_le_exp]
  linarith [abs_sq_le k,sq_nonneg (k:ℝ)]

theorem fee_four : Harmonic.fee 4 ≤ 3/2 := by
  have hh : exp (-4) ≤ 1/5 := by
    rw [exp_neg,← one_div];exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 4])
  have he := one_div_le_one_div_of_le (by norm_num : 0 < (4:ℝ)/5)
    (by linarith : 4/5 ≤ 1-exp (-4))
  rw [one_div,one_div] at he
  rw [Harmonic.fee]
  linarith

theorem cold_price (hd : d ≤ 1) (n : ℕ) : price d n (cold n) ≤ 1/2 := by
  have hh := Harmonic.sum_shell (by norm_num : (0:ℝ) < 4)
  rw [cold,cut_price]
  have he : price d n (fun k => point k - bell 6 k) + price d n point ≤
      ∑ k ∈ band n, exp (|(k:ℝ)| * (-4)) := by
    rw [price,price,← sum_add_distrib]
    refine sum_le_sum fun k _ => ?_
    by_cases h : k = 0
    · simp [h,point,toll,bell]
    rw [point,ite_eq_right h,zero_sub,abs_zero,zero_mul,add_zero,abs_neg,abs_of_nonneg
      (bell_nonneg ..),toll,bell,← exp_add,exp_le_exp]
    linarith [abs_sq_le k,mul_le_mul_of_nonneg_left hd (abs_nonneg (k:ℝ)),sq_nonneg (k:ℝ)]
  rw [price_point] at he
  have hx := he.trans (hh.summable.sum_le_tsum _ fun _ _ => (exp_pos _).le)
  rw [hh.tsum_eq] at hx
  linarith only [hx,fee_four]

end Theta
end Plaquette
