module

public import Plaquette.PolarGain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Uniform slack for the square of the error in the Casimir per group, including near zero magnetic quantum number. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crown
open Filter Topology
variable {t w v u x y r q n γ : ℝ}

theorem gain_low (ht : 38 ≤ t) (hl : 0 ≤ u) (hu : u ≤ 1/4) :
    gain t u ≤ 1+3*t/32 := by
  have eh : mass (t*u) ≤ 2 * Real.exp (t*u/2) := by
    rw [mass,two_mul]
    exact add_le_add_left (Real.exp_le_exp.mpr (by nlinarith)) _
  have he := Real.log_le_log (mass_pos _) eh
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_exp] at he
  have hx : u-u^2 ≤ 3/16 := by nlinarith
  unfold gain
  linarith only [he,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),
    mul_le_mul_of_nonneg_left hx (by linarith : 0 ≤ t)]

theorem Saddle.gap_nonneg (h : Saddle t w) (hl : 0 ≤ u) (hu : u ≤ 1/2) :
    gain t u + (u^2-w^2)^2 ≤ gain t w := by
  have hw := h.right
  have hp := h.left
  rcases le_total (1/4) u with h'|h'
  · have h₀ : (u+w)^2 ≤ 1 := by nlinarith
    rw [show u^2-w^2=(u-w)*(u+w) by ring,mul_pow]
    exact (add_le_add_right (mul_le_of_le_one_right (sq_nonneg _) h₀) _).trans (h.peak h')
  have hr : |u^2-w^2| ≤ (1/4:ℝ) := abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  nlinarith [h.high,gain_low h.high hl h',h.floor,sq_le_sq.mpr (show |u^2-w^2| ≤ |1/4| by
    rwa [abs_of_pos (by norm_num : (0:ℝ)<1/4)])]

theorem Saddle.gap (h : Saddle t w) (hu : |u| ≤ 1/2) :
    gain t u + (u^2-w^2)^2 ≤ gain t w := by
  have hp := h.gap_nonneg (abs_nonneg _) hu
  rw [sq_abs] at hp
  rcases le_total 0 u with hu|hu
  · rwa [abs_of_nonneg hu] at hp
  rwa [abs_of_nonpos hu,gain_even] at hp

end Crown
end Plaquette
