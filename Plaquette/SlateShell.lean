module

public import Plaquette.Slate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Four nearest neighbours of a point and their radial product. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Height
namespace Slate
open Real Filter Topology
set_option synthInstance.maxSize 4096
variable {n : ℕ} {x y : ℝ}


def d (x y : ℝ) := x^2+y^2
def p (x y : ℝ) := d (x+1) y * d (x-1) y
def q (x y : ℝ) := d x (y+1) * d x (y-1)
def w (x y : ℝ) := p x y * q x y

theorem d_ge (hx : 16 ≤ x) (y : ℝ) : 16*x ≤ d x y := by
  unfold d
  nlinarith [sq_nonneg y]

theorem big (hx : 16 ≤ x) (y : ℝ) : 256 ≤ d x y := by
  linarith [d_ge hx y]

theorem pos (hx : 16 ≤ x) (y : ℝ) :
    0 < d x y ∧ 0 < d (x+1) y ∧ 0 < d (x-1) y ∧ 0 < d x (y+1) ∧ 0 < d x (y-1) := by
  have : 0 < x := by linarith
  have : 0 < x-1 := by linarith
  unfold d
  exact ⟨by positivity,by positivity,by positivity,by positivity,by positivity⟩

theorem component (x y : ℝ) : |x^2-y^2| ≤ d x y := by
  unfold d
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg x,sq_nonneg y]

theorem w_eq (x y : ℝ) :
    w x y = (d x y ^ 2 + 1)^2 - 4*(x^2-y^2)^2 := by unfold w p q d; ring

theorem w_bound (hx : 16 ≤ x) (y : ℝ) :
    |w x y - d x y ^ 4| ≤ 3 * d x y ^ 2 := by
  have ht := pow_le_pow_left₀ (abs_nonneg _) (component x y) 2
  rw [sq_abs] at ht
  rw [w_eq,abs_le]
  constructor <;> nlinarith only [ht,sq_nonneg (x^2-y^2),big hx y]

theorem w_two (hx : 16 ≤ x) (y : ℝ) :
    d x y ^ 4 / 2 ≤ w x y ∧ w x y ≤ 2 * d x y ^ 4 := by
  have h : 6 ≤ d x y ^ 2 := by nlinarith [big hx y]
  have h' := mul_le_mul_of_nonneg_left h (sq_nonneg (d x y))
  obtain ⟨h₁,h₂⟩ := abs_le.mp (w_bound hx y)
  constructor <;> linarith

end Slate
end Height
end Plaquette
