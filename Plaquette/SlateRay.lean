module

public import Plaquette.SlateLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! A radial barrier modified by a dipole. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Height
namespace Slate
open Real Filter Topology
set_option synthInstance.maxSize 4096
variable {n : ℕ} {x y : ℝ}


def dip (x y : ℝ) := (x-1) / d x y

set_option maxHeartbeats 600000 in
theorem dip_eq (hx : 16 ≤ x) (y : ℝ) :
    delta dip x y * d x y * w x y =
      4*(d x y^3 + (x-1)*(w x y-d x y^4-d x y^2) +
        2*x*d x y*(x^2-y^2) + d x y) := by
  obtain ⟨hd,a,b,c,e⟩ := pos hx y
  unfold delta dip w p q
  field_simp
  unfold d
  ring

theorem dip_pos (hx : 16 ≤ x) (y : ℝ) : 1/(d x y ^ 2) ≤ delta dip x y := by
  have hp := (pos hx y).1
  have hw : 0 < w x y := lt_of_lt_of_le (by positivity) (w_two hx y).1
  have hl : -4*d x y ^ 2 ≤ w x y-d x y ^ 4-d x y ^ 2 := by
    linarith only [(abs_le.mp (w_bound hx y)).1]
  have ha := mul_le_mul_of_nonneg_left hl (show 0 ≤ x-1 by linarith)
  have hx' : 0 < x := by linarith
  have hb := mul_le_mul_of_nonneg_left (abs_le.mp (component x y)).1
    (show 0 ≤ 2*x*d x y by positivity)
  have hc := mul_le_mul_of_nonneg_left (d_ge hx y) (sq_nonneg (d x y))
  have hq : 2*d x y ^ 3 ≤ delta dip x y * d x y * w x y := by
    rw [dip_eq hx y]
    linarith only [ha,hb,hc,hp,sq_nonneg (d x y),pow_pos hp 3]
  apply le_of_mul_le_mul_right _ (mul_pos hp hw)
  rw [← mul_assoc (delta dip _ _)]
  refine le_trans ?_ hq
  field_simp
  linarith only [(w_two hx y).2]

end Slate
end Height
end Plaquette
