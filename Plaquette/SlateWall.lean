module

public import Plaquette.SlateRay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Barriers on the diagonal, the outer boundary and the fixed inner boundary. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Height
namespace Slate
open Real Filter Topology
set_option synthInstance.maxSize 4096
variable {n : ℕ} {x y : ℝ}


def wall (L x y : ℝ) := 4096 * (dip x y + x * (2*L-x)/L^2)

theorem wall_delta (L x y : ℝ) :
    delta (wall L) x y = 4096 * (delta dip x y + 2/L^2) := by
  simp only [delta,wall,div_eq_mul_inv]
  ring

theorem wall_strict (hx : 16 ≤ x) (y : ℝ) {L : ℝ} (hl : 0 < L) :
    |2*π/L^2 - delta ell x y| < delta (wall L) x y := by
  refine (abs_sub _ _).trans_lt ?_
  rw [abs_of_pos (by positivity : 0 < 2*π/L^2),wall_delta]
  have hc : 2*π/L^2 < 8/L^2 := by
    apply (div_lt_div_iff_of_pos_right (by positivity)).mpr
    linarith [Real.pi_lt_four]
  have hp := (pos hx y).1
  have hd : |delta ell x y| ≤ 3*delta dip x y := by
    refine le_trans (ell_est hx y) ?_
    rw [show 3/d x y ^ 2 = 3*(1/d x y ^ 2) by ring]
    exact mul_le_mul_of_nonneg_left (dip_pos hx y) (by norm_num)
  simp only [div_eq_mul_inv] at hc ⊢
  linarith only [abs_nonneg (delta ell x y),hd,hc,show 0 < (L^2)⁻¹ by positivity]

theorem wall_cost (hx : 16 ≤ x) (hy : |y| ≤ x) {L : ℝ} (hl : 2*x ≤ L) :
    1024/x + 4096*x/L ≤ wall L x y ∧ wall L x y ≤ 4096/x + 8192*x/L := by
  have ha : 0 < x := by linarith
  have hb : 0 < L := by linarith
  have hd := (pos hx y).1
  have ht := pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [sq_abs] at ht
  have hc : 1/(4*x) ≤ dip x y ∧ dip x y ≤ 1/x := by
    unfold dip
    constructor <;> field_simp <;> unfold d <;>
      nlinarith [sq_nonneg y,mul_le_mul_of_nonneg_left hx ha.le]
  have hu : x/L ≤ x*(2*L-x)/L^2 ∧ x*(2*L-x)/L^2 ≤ 2*x/L := by
    constructor <;> field_simp <;> linarith
  unfold wall
  simp only [div_eq_mul_inv,mul_inv_rev] at hc hu ⊢
  constructor <;> linarith only [hc.1,hc.2,hu.1,hu.2]

end Slate
end Height
end Plaquette
