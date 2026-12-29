module

public import Plaquette.HypEdge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Exact discrete second difference of the shifted derivative. Both half-integer Gaussians are antisymmetric. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Theta
open Filter Topology Real
open Coarse.Choices
open scoped Classical

variable {u v w a b c t x y q s h d r p M N : ℝ} {j k l m : ℤ} {i n L : ℕ}


def shift (t : ℝ) (b m : ℤ) := exp (t*((b:ℝ)*m-(m:ℝ)^2))
def half (t : ℝ) (b m : ℤ) := signAt m * shift t b m
def ratio (t : ℝ) (k m : ℤ) := jump t m * shift t (2*k) m
def total (t : ℝ) (k : ℤ) := ∑' m, ratio t k m

theorem raw_identity (hx : x ≠ 0) :
    raw x * (exp (2*x) + exp (-(2*x)) - 2) = exp x + exp (-x) := by
  rw [show exp (2*x) + exp (-(2*x)) - 2 = 4 * sinh x ^ 2 by
    rw [← show 2*cosh (2*x) = exp (2*x) + exp (-(2*x)) by rw [cosh_eq]; ring,
      cosh_two_mul,cosh_sq]; ring,raw,cosh_eq]
  have := sinh_ne_zero.mpr hx
  field_simp
  norm_num

theorem shift_plus (t : ℝ) (b m k : ℤ) :
    shift t (b+k) m = shift t b m * exp ((k:ℝ)*(t*m)) := by
  rw [shift,shift,← exp_add];congr 1;push_cast;ring

theorem diff_ratio (ht : 0 < t) (k m : ℤ) :
    ratio t (k+1) m + ratio t (k-1) m - 2*ratio t k m =
      half t (2*k+1) m + half t (2*k-1) m + if m = 0 then 2 else 0 := by
  by_cases h : m = 0
  · norm_num [h,ratio,jump_zero,half,shift,signAt]
  have hm : t*m ≠ 0 := mul_ne_zero ht.ne' (by exact_mod_cast h)
  rw [ite_eq_right h,add_zero,ratio,ratio,ratio,half,half,jump,
    show 2*(k+1) = 2*k+2 by ring,show 2*(k-1) = 2*k+(-2) by ring,
    show 2*k-1 = 2*k+(-1) by ring,shift_plus,shift_plus,shift_plus,shift_plus]
  push_cast
  simp only [one_mul,neg_mul]
  linear_combination signAt m * shift t (2*k) m * raw_identity hm

theorem half_cancel (t : ℝ) {b' : ℤ} (h : b' % 2 = (1:ℤ)) :
    ∑' m, half t b' m = 0 := by
  have hg (m : ℤ) : half t b' (b'-m) = -half t b' m := by
    rw [half,half,sign_swap (k:=m) (by omega),neg_mul,shift,shift]
    push_cast
    rw [show (b':ℝ)*((b':ℝ)-m)-((b':ℝ)-m)^2 = (b':ℝ)*m-(m:ℝ)^2 by ring]
  have he := (Equiv.subLeft b').tsum_eq (half t b')
  change (∑' m, half t b' (b'-m)) = _ at he
  simp only [hg,tsum_neg] at he
  linarith

end Theta
end Plaquette
