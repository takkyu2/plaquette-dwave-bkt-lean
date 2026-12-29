module

public import Plaquette.BellAssoc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A weighted absolute sum that pays for a background field after integrating an integer shift. -/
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


def toll (d : ℝ) (k : ℤ) := exp (|(k:ℝ)| * d)
def price (d : ℝ) (n : ℕ) (f : ℤ → ℝ) := ∑ i ∈ band n, |f i| * toll d i

theorem toll_pos (d : ℝ) (k : ℤ) : 0 < toll d k := exp_pos _
theorem toll_one (hd : 0 ≤ d) (k : ℤ) : 1 ≤ toll d k :=
  one_le_exp_iff.mpr (mul_nonneg (abs_nonneg _) hd)

theorem toll_add (hd : 0 ≤ d) (k j : ℤ) : toll d (k+j) ≤ toll d k*toll d j := by
  rw [toll,toll,toll,← exp_add,exp_le_exp,Int.cast_add,← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le ..) hd

theorem price_nonneg (d : ℝ) (n : ℕ) (f : ℤ → ℝ) : 0 ≤ price d n f :=
  sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (toll_pos ..).le

theorem price_zero (d : ℝ) (n : ℕ) : price d n 0 = 0 := by simp [price]

theorem price_point (d : ℝ) (n : ℕ) : price d n point = 1 := by
  simp [price,point,apply_ite abs,ite_mul,toll]

theorem price_add (d : ℝ) (n : ℕ) (f g : ℤ → ℝ) :
    price d n (fun i => f i + g i) ≤ price d n f + price d n g := by
  rw [price,price,price,← sum_add_distrib]
  exact sum_le_sum fun i _ => by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (abs_add_le ..) (toll_pos ..).le

theorem price_scale (d : ℝ) (n : ℕ) (f : ℤ → ℝ) (x : ℝ) :
    price d n (fun i => x*f i) = |x| * price d n f := by
  simp only [price,abs_mul,mul_sum,mul_assoc]

theorem Small.price_eq (hf : Small n f) (hi : n ≤ i) (d : ℝ) :
    price d i f = price d n f := by
  symm
  exact sum_subset (band_mono hi) fun j _ hj => by rw [hf.vanish j hj,abs_zero,zero_mul]

theorem price_con (hd : 0 ≤ d) (n : ℕ) (hg : Small i g) (f : ℤ → ℝ) :
    price d (n+i) (con n f g) ≤ price d n f * price d i g := by
  have h : Small i (fun j => |g j|) := ⟨fun j hj => by rw [hg.vanish j hj,abs_zero],
    fun j => by rw [hg.reflect]⟩
  refine le_trans (b:=∑ k ∈ band (n+i), con n (fun j => |f j|) (fun j => |g j|) k * toll d k)
    (sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (toll_pos ..).le) ?_
  · simp only [con,← abs_mul]
    exact abs_sum_le_sum_abs ..
  rw [con_test n h,price,sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [price,mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [mul_left_comm (toll d j)]
  exact mul_le_mul_of_nonneg_left (toll_add hd j k) (abs_nonneg _)

end Theta
end Plaquette
