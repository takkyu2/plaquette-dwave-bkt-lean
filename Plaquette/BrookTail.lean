module

public import Plaquette.CloudArc
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Integrate the inverse-square charge tail without losing a power of the arc length. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Brook
open Filter Topology Metric MeasureTheory Cloud
open scoped Interval
variable {f g v u : ℝ → ℂ} {F G : ℂ → ℂ} {x y z c : ℂ} {k n : ℕ}
  {R M A B S T D C d a b t r h p q l : ℝ}

def pool (f : ℝ → ℂ) (r : ℝ) := ∫ t in -r..r, f t

theorem real (hf : Continuous f) (r : ℝ) :
    (pool f r).re = ∫ t in -r..r, (f t).re :=
  (Complex.reCLM.intervalIntegral_comp_comm (hf.intervalIntegrable _ _)).symm

theorem outer (hf : Continuous f) (ha : 0 < a) (hab : a ≤ b)
    (hc : 0 ≤ C) (hh : ∀ t ∈ Set.Icc a b, t^2*‖f t‖ ≤ C) :
    ‖∫ t in a..b, f t‖ ≤ C/a := by
  have hn : 0 ∉ Set.uIcc a b := by
    rw [Set.uIcc_of_le hab]; exact fun h => ha.not_ge h.1
  have hg : ContinuousOn (fun t : ℝ => C * t^(-2:ℤ)) (Set.uIcc a b) :=
    continuousOn_const.mul (continuousOn_id.zpow₀ (-2) (fun x ht =>
      Or.inl (show x ≠ (0:ℝ) by intro he;exact hn (he ▸ ht))))
  refine (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
  refine le_trans (intervalIntegral.integral_mono_on hab (hf.norm.intervalIntegrable _ _)
    hg.intervalIntegrable (fun t ht => ?_)) ?_
  · have ht' := ha.trans_le ht.1
    rw [zpow_neg,zpow_ofNat,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
    exact hh t ht
  rw [intervalIntegral.integral_const_mul,integral_zpow (Or.inr ⟨by decide,hn⟩)]
  have hb := ha.trans_le hab
  norm_num
  linarith [mul_nonneg hc (inv_pos.mpr hb).le,show C/a = C*a⁻¹ by ring]

theorem tail (hf : Continuous f) (ha : 0 < a) (hab : a ≤ b)
    (hc : 0 ≤ C) (hh : ∀ t, a ≤ |t| → |t| ≤ b → t^2*‖f t‖ ≤ C) :
    ‖pool f b - pool f a‖ ≤ 2*C/a := by
  have h₁ := outer hf ha hab hc fun t ht => hh t (ht.1.trans (le_abs_self _))
    (by rw [abs_of_pos (ha.trans_le ht.1)];exact ht.2)
  have h₂ := outer (hf.comp continuous_neg) ha hab hc fun t ht => by
    simpa using hh (-t) (by rw [abs_neg];exact ht.1.trans (le_abs_self _))
      (by rw [abs_neg,abs_of_pos (ha.trans_le ht.1)];exact ht.2)
  simp only [Function.comp_apply,intervalIntegral.integral_comp_neg] at h₂
  have he : pool f b - pool f a = (∫ t in -b..-a, f t) + (∫ t in a..b, f t) := by
    rw [pool,pool,← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (-b) (-a)) (hf.intervalIntegrable _ _),
      ← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (-a) a)
      (hf.intervalIntegrable _ _)]
    abel
  rw [he]
  exact (norm_add_le ..).trans ((add_le_add h₂ h₁).trans_eq (by ring))

end Brook
end Plaquette
