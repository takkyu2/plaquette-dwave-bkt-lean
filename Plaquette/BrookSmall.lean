module

public import Plaquette.BrookCenter
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Transport from the clipped central arc to full Fourier coefficients, with a single absolute price. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Brook
open Filter Topology Metric MeasureTheory Cloud
open scoped Interval
variable {f g v u : ℝ → ℂ} {F G : ℂ → ℂ} {x y z c : ℂ} {k n : ℕ}
  {R M A B S T D C d a b t r h p q l : ℝ}

variable {E Z : ℝ} {F₀ G₀ : ℂ → ℂ}

theorem pool_le (hr : 0 ≤ r) (hh : ∀ t, |t| ≤ r → ‖f t‖ ≤ C) :
    ‖pool f r‖ ≤ 2*r*C := by
  refine le_trans (intervalIntegral.norm_integral_le_of_norm_le_const (C:=C) ?_) ?_
  · intro t ht
    rw [Set.uIoc_of_le (by linarith : -r ≤ r)] at ht
    exact hh t (abs_le.mpr ⟨ht.1.le,ht.2⟩)
  rw [abs_of_nonneg (by linarith : 0 ≤ r - -r)]
  exact le_of_eq (by ring)

def bill (E C r : ℝ) := 8*E + 2*C/r

def ArcFee (Z E C : ℝ) (F F₀ : ℂ → ℂ) : Prop :=
  (∀ t : ℝ, |t| ≤ Real.pi → ‖F (angle t)-F₀ (angle t)‖ ≤ E*Z) ∧
  ∀ t : ℝ, |t| ≤ Real.pi → t^2*‖F (angle t)‖ ≤ C*Z

theorem Span.pay (w : Span R M r h) (he : 0 ≤ E) (hc : 0 ≤ C) (hz : 0 ≤ Z)
    (hf : Continuous F) (hf₀ : Continuous F₀) (fee : ArcFee Z E C F F₀) (k : ℕ) :
    ‖pool (wave F k) Real.pi - pool (wave F₀ k) r‖ ≤ bill E C r * Z := by
  have hr := w.pos.trans_le w.le
  have ho := tail (cont hf k) hr w.circle (mul_nonneg hc hz)
    (fun t _ ht => by rw [wave_norm];exact fee.2 t ht)
  have hu : ‖pool (wave F k) r - pool (wave F₀ k) r‖ ≤ 2*r*(E*Z) := by
    rw [pool,pool,← intervalIntegral.integral_sub ((cont hf k).intervalIntegrable _ _)
      ((cont hf₀ k).intervalIntegrable _ _)]
    refine pool_le (f:=fun t => wave F k t - wave F₀ k t) hr.le (fun t ht => ?_)
    rw [wave,wave,← mul_sub,norm_mul,spin_norm,one_mul]
    exact fee.1 t (ht.trans w.circle)
  rw [← sub_add_sub_cancel _ (pool (wave F k) r)]
  refine (norm_add_le ..).trans ((add_le_add ho hu).trans ?_)
  unfold bill
  rw [show 2*(C*Z)/r = 2*C/r*Z by ring]
  linarith only [mul_le_mul_of_nonneg_right (w.circle.trans (by linarith
    [Real.pi_lt_four] : Real.pi ≤ 4)) (mul_nonneg he hz)]

end Brook
end Plaquette
