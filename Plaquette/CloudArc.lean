module

public import Plaquette.CloudPhase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A central lower bound and an insertion estimate with no division by a small Fourier coefficient. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Cloud
open Filter Topology Metric Coarse.Sky
variable {F f g p : ℂ → ℂ} {x y z : ℂ} {R M A B S t : ℝ} {k n : ℕ}

theorem Input.arc (h : Input R M k F) (ht : |t| < R/2)
    (hh : 128*M/R^3*|t|^3 ≤ 1/8) :
    ‖F (angle t)‖ ≤ 2*(wave F k t).re ∧
      (32*M/R^2*t^2 ≤ 1 → (F 0).re/6 ≤ (wave F k t).re) := by
  obtain ⟨a,w,ha,hw,he⟩ := h.angle_form ht
  obtain ⟨h₁,h₂⟩ := near (hw.trans hh)
  have hp := h.unit
  rw [← wave_norm F k t,he,norm_mul,Complex.re_ofReal_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (mul_pos (Real.exp_pos _) hp)]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h₁
      (mul_pos (Real.exp_pos (-a*t^2)) hp).le]
  intro hs
  have hx : 1/3 ≤ Real.exp (-a*t^2) := by
    rw [neg_mul,Real.exp_neg,one_div]
    exact (inv_le_inv₀ (by norm_num) (Real.exp_pos _)).mpr
      ((Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right ((le_abs_self _).trans ha)
        (sq_nonneg _)).trans hs)).trans (by linarith [Real.exp_one_lt_d9]))
  linarith only [mul_le_mul (mul_le_mul_of_nonneg_right hx hp.le) h₂
    (by norm_num : (0:ℝ) ≤ 1/2) (mul_pos (Real.exp_pos _) hp).le]

theorem Input.ratio (h : Input R M k F) (hg : DifferentiableOn ℂ g (disk R))
    (hb : ∀ z ∈ disk R, ‖g z‖ ≤ B*‖F z‖) (ht : |t| < R) :
    ‖wave g k t - (g 0 / F 0) * wave F k t‖ ≤ 2*B/R * |t| * ‖F (angle t)‖ := by
  have hz : angle t ∈ disk R := mem_ball_zero_iff.mpr (by rwa [angle_norm])
  have hc (z) (he : z ∈ disk R) : ‖g z/F z‖ ≤ B := by
    rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (h.safe _ he))]
    exact hb z he
  have hu := Air.move (hg.div h.smooth h.safe) hc h.radius (Set.Subset.refl _) hz
  rw [dist_eq_norm_sub,dist_zero_right,angle_norm] at hu
  rw [show wave g k t = g (angle t) / F (angle t) * wave F k t by
    rw [wave,wave,mul_left_comm,div_mul_cancel₀ _ (h.safe _ hz)],← sub_mul,norm_mul,wave_norm]
  exact mul_le_mul_of_nonneg_right hu (norm_nonneg _)

end Cloud
end Plaquette
