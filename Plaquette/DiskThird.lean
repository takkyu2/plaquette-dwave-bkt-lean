module

public import Plaquette.Peel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Uniform Taylor bounds, including when the evaluation point is outside the disk. In that case only one extra value is needed. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Test
open Height


variable {P : ℂ → ℂ} {M x : ℝ}

theorem InDisk.positive (h : InDisk P x⁻¹ M) (hx : 0 < x) : 0 ≤ M :=
  (norm_nonneg _).trans (h.origin (by positivity))

theorem InDisk.first (h : InDisk P x⁻¹ M) (hx : 0 < x) : ‖deriv P 0‖ ≤ 2*M*x := by
  rw [← peel_deriv]
  have hr := inv_pos.mpr hx
  simpa [div_inv_eq_mul] using (h.less hr).origin hr

theorem InDisk.second (h : InDisk P x⁻¹ M) (hx : 0 < x) :
    ‖deriv (deriv P) 0/2‖ ≤ 4*M*x^2 := by
  rw [← peel_twice h.1]
  have hr := inv_pos.mpr hx
  exact (((h.less hr).less hr).origin hr).trans_eq (by simp only [div_inv_eq_mul]; ring)

theorem peel_point (P : ℂ → ℂ) : peel P 1 = P 1 - P 0 := by
  simpa only [one_mul] using peel_eq P 1

theorem InDisk.change (h : InDisk P x⁻¹ M) (hx : 0 < x) (he : ‖P 1‖ ≤ M) :
    ‖P 1-P 0‖ ≤ 2*M*x := by
  have hr := inv_pos.mpr hx
  rcases le_total 1 x with hh|hh
  · exact (norm_sub_le ..).trans ((add_le_add he (h.origin hr)).trans
      ((two_mul M).symm.trans_le (le_mul_of_one_le_right
        (mul_nonneg (by norm_num) (h.positive hx)) hh)))
  rw [← peel_point]
  exact ((h.less hr).2 1 (by rw [norm_one,one_le_inv₀ hx]; exact hh)).trans_eq (by simp only [div_inv_eq_mul])

theorem InDisk.peeled (h : InDisk P x⁻¹ M) (hx : 0 < x) :
    InDisk (peel P) x⁻¹ (2*M*x) := by
  simpa [div_inv_eq_mul] using h.less (inv_pos.mpr hx)

theorem InDisk.afterFirst (h : InDisk P x⁻¹ M) (hx : 0 < x) (he : ‖P 1‖ ≤ M) :
    ‖P 1 - P 0 - deriv P 0‖ ≤ 4*M*x^2 := by
  rw [← peel_deriv,← peel_point]
  exact ((h.peeled hx).change hx (by rw [peel_point]; exact h.change hx he)).trans_eq (by ring)

theorem InDisk.afterSecond (h : InDisk P x⁻¹ M) (hx : 0 < x) (he : ‖P 1‖ ≤ M) :
    ‖P 1 - P 0 - deriv P 0 - deriv (deriv P) 0/2‖ ≤ 8*M*x^3 := by
  rw [← peel_twice h.1,peel_deriv (peel P),← peel_deriv P,← peel_point]
  exact ((h.peeled hx).afterFirst hx (by rw [peel_point]; exact h.change hx he)).trans_eq (by ring)

end Test
end Plaquette
