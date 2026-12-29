module

public import Plaquette.HeightLap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! An elementary finite-box trace inequality on both coordinate circles, including odd lengths. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Height
open Tensor

variable {n : ℕ}

def walk (x : Coord n) (t : ℕ) := x + (t : Coord n)

theorem walk_zero (x : Coord n) : walk x 0 = x := by simp [walk]
theorem walk_next (x : Coord n) (t : ℕ) : walk x (t+1) = walk x t + 1 := by
  simp [walk,add_assoc]

theorem walk_covered (F : Coord n → ℝ) (x : Coord n) {s : ℕ} (h : s ≤ side n) :
    ∑ t ∈ range s, F (walk x t)^2 ≤ ∑ y, F y ^ 2 := by
  have hi : Set.InjOn (walk x) ↑(range s) := by
    intro i hi j hj he
    have hv := congrArg ZMod.val (add_left_cancel (show x+(i:Coord n)=x+(j:Coord n) from he))
    rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le (mem_range.mp hi) h),
      ZMod.val_natCast_of_lt (lt_of_lt_of_le (mem_range.mp hj) h)] at hv
    exact hv
  rw [← sum_image (f:=fun y => F y ^ 2) hi]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

def jumps (F : Coord n → ℝ) (x : Coord n) := F (x+1) - F x

theorem walk_bound (F : Coord n → ℝ) (x : Coord n) {s t : ℕ} (ht : t < s)
    (h : s ≤ side n) :
    (F (walk x t) - F x)^2 ≤ s * ∑ y, jumps F y ^ 2 := by
  have hh := sum_mul_sq_le_sq_mul_sq (range t) (fun _ => (1:ℝ)) (fun i => jumps F (walk x i))
  have he := Finset.sum_range_sub (fun i => F (walk x i)) t
  simp only [walk_next,walk_zero] at he
  simp only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one] at hh
  rw [← he]
  exact hh.trans (mul_le_mul (by exact_mod_cast ht.le)
    (walk_covered (jumps F) x (ht.le.trans h)) (by positivity) (by positivity))

theorem trace_axis (F : Coord n → ℝ) (x : Coord n) {s : ℕ} (h : s ≤ side n) :
    s*F x^2 ≤ 2*(∑ y, F y ^ 2) + 2*(s:ℝ)^2*∑ y, jumps F y ^ 2 := by
  have e (t : ℕ) (ht : t ∈ range s) :
      F x^2 ≤ 2*F (walk x t)^2+2*s*∑ y, jumps F y^2 := by
    linarith [walk_bound F x (mem_range.mp ht) h,sq_nonneg (F x - 2*F (walk x t))]
  have he := sum_le_sum e
  rw [sum_const,card_range,nsmul_eq_mul,sum_add_distrib,← Finset.mul_sum,
      sum_const,card_range,nsmul_eq_mul,
      show (s:ℝ)*(2*s*∑ y, jumps F y^2) = 2*(s:ℝ)^2*∑ y, jumps F y^2 by ring] at he
  linarith [walk_covered F x h]

end Height
end Plaquette
