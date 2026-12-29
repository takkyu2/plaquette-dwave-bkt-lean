module

public import Plaquette.SlateShell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Euclidean log radius is discrete harmonic up to an inverse fourth power. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Height
namespace Slate
open Real Filter Topology
set_option synthInstance.maxSize 4096
variable {n : ℕ} {x y : ℝ}


def delta (f : ℝ → ℝ → ℝ) (x y : ℝ) :=
  4*f x y - f (x+1) y - f (x-1) y - f x (y+1) - f x (y-1)
def ell (x y : ℝ) := log (d x y)/2

theorem ell_eq (hx : 16 ≤ x) (y : ℝ) :
    2*delta ell x y = log (d x y ^ 4) - log (w x y) := by
  obtain ⟨_,a,b,c,e⟩ := pos hx y
  unfold delta ell w p q
  rw [log_pow,log_mul (mul_pos a b).ne' (mul_pos c e).ne',log_mul a.ne' b.ne',
    log_mul c.ne' e.ne']
  norm_num
  ring

theorem ell_est (hx : 16 ≤ x) (y : ℝ) : |delta ell x y| ≤ 3/(d x y ^ 2) := by
  have hp := (pos hx y).1
  have hw := (w_two hx y).1
  have hv : 0 < w x y := lt_of_lt_of_le (by positivity) hw
  obtain ⟨h₁,h₂⟩ := abs_le.mp (w_bound hx y)
  have ht : d x y ^ 2 * (d x y ^ 4 - w x y) ≤ 6*w x y := by
    linarith only [mul_le_mul_of_nonneg_left (neg_le_neg h₁) (sq_nonneg (d x y)),hw]
  have hf : w x y - d x y ^ 4 ≤ 6*d x y ^ 2 := by linarith [sq_nonneg (d x y)]
  have hr := log_le_sub_one_of_pos (show 0 < d x y ^ 4 / w x y by positivity)
  have hl := log_le_sub_one_of_pos (show 0 < w x y / d x y ^ 4 by positivity)
  rw [log_div (by positivity) hv.ne',← ell_eq hx y] at hr
  rw [log_div hv.ne' (by positivity),← neg_sub,← ell_eq hx y] at hl
  rw [abs_le,neg_le]
  constructor
  · apply le_trans (b:=(w x y / d x y ^ 4 - 1)/2) (by linarith only [hl])
    field_simp
    linarith only [hf]
  apply le_trans (b:=(d x y ^ 4 / w x y - 1)/2) (by linarith only [hr])
  field_simp
  linarith only [ht]

end Slate
end Height
end Plaquette
