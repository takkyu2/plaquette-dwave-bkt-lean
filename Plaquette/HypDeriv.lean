module

public import Plaquette.HypSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Convolution by the signed shifts gives the exact derivative of the integer Gaussian, up to normalization. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Theta
open Filter Topology Real
open Coarse.Choices
open scoped Classical

variable {u v w a b c t x y q s h d r p M N : ℝ} {j k l m : ℤ} {i n L : ℕ}


theorem symmetric (t : ℝ) (k : ℤ) : total t (-k) = total t k := by
  rw [total,total,← (Equiv.neg ℤ).tsum_eq (ratio t (-k))]
  refine tsum_congr fun m => ?_
  change ratio t (-k) (-m) = _
  simp [ratio,shift,jump_neg]

theorem increment (ht : 0 < t) (m : ℕ) :
    total t (m+1) = total t m + 2*m + 1 := by
  induction m with
  | zero =>
    have hh := total_diff ht 0
    rw [zero_add,zero_sub,symmetric] at hh
    push_cast;linarith
  | succ m ih =>
    push_cast
    have hh := total_diff ht (m+1)
    rw [add_sub_cancel_right] at hh
    linarith only [hh,ih]

theorem total_value (ht : 0 < t) (k : ℤ) :
    total t k = total t 0 + (k:ℝ)^2 := by
  have h (n : ℕ) : total t n = total t 0 + (n:ℝ)^2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,increment ht,ih]
      push_cast;ring
  rcases k with k|k
  · exact_mod_cast h k
  rw [Int.negSucc_eq,symmetric]
  simpa only [Nat.cast_add,Nat.cast_one,Int.cast_neg,neg_sq,Int.cast_add,Int.cast_natCast,Int.cast_one] using h (k+1)

theorem ratio_bell (t : ℝ) (k m : ℤ) :
    ratio t k m * bell t k = jump t m * bell t (k-m) := by
  rw [ratio,mul_assoc,shift,bell,bell,← exp_add]
  congr 2;push_cast;ring

theorem derivative (ht : 0 < t) (k : ℤ) :
    HasSum (fun m => jump t m * bell t (k-m))
      ((total t 0 + (k:ℝ)^2)*bell t k) := by
  rw [← total_value ht k]
  exact ((ratio_sum ht k).hasSum.mul_right (bell t k)).congr_fun
    (fun m => (ratio_bell t k m).symm)

theorem center (ht : 0 < t) : HasSum (fun m => jump t m * bell t m) (total t 0) := by
  simpa [bell] using derivative ht 0

end Theta
end Plaquette
