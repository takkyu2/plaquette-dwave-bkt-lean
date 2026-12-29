module

public import Plaquette.RushSpeed
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! An integrated differential inequality for a finite sum of operator norms. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Charge
open Matrix NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {ι κ J : Type} [Fintype κ] [DecidableEq κ]
  {A B C D X Y W H : CM κ} {K R a b t u v : ℝ} {s : Bool} {z : ℂ}

open MeasureTheory Set
theorem decay {f g : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (g x) x)
    (hb : ∀ x, 0 ≤ x → g x ≤ K*f x) (ht : 0 ≤ t) : f t ≤ f 0 * Real.exp (K*t) := by
  have hh (x : ℝ) : HasDerivAt (fun y => f y * Real.exp (-K*y))
      ((g x - K*f x)*Real.exp (-K*x)) x := by
    convert (hd x).mul (((hasDerivAt_id' x).const_mul (-K)).exp) using 1
    ring
  have hh' := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici (0:ℝ))
    (continuous_iff_continuousAt.mpr fun x => (hh x).continuousAt).continuousOn
    (fun x _ => (hh x).hasDerivWithinAt)
    (fun x hx => mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hb x (interior_subset hx)))
      (Real.exp_pos _).le)
  have he := hh' (le_rfl : (0:ℝ) ∈ Set.Ici 0) ht ht
  simp only [mul_zero,Real.exp_zero,mul_one,neg_mul,Real.exp_neg,← div_eq_mul_inv] at he
  exact (div_le_iff₀ (Real.exp_pos _)).mp he

theorem gron (hk : 0 ≤ K) [Fintype J] {f g : J → ℝ → CM κ}
    (hd : ∀ i t, HasDerivAt (f i) (g i t) t) (hc : ∀ i, Continuous (g i))
    (hb : ∀ t, ∑ i, ‖g i t‖ ≤ K * ∑ i, ‖f i t‖) (ht : 0 ≤ t) :
    ∑ i, ‖f i t‖ ≤ (∑ i, ‖f i 0‖) * Real.exp (K*t) := by
  let q (t : ℝ) := ∑ i, ‖g i t‖
  let p (t : ℝ) := (∑ i, ‖f i 0‖) + ∫ u in (0:ℝ)..t, q u
  have hq : Continuous q := continuous_finsetSum _ fun i _ => (hc i).norm
  have hp (t) : HasDerivAt p (q t) t := (intervalIntegral.integral_hasDerivAt_right
    (hq.intervalIntegrable 0 t) (hq.stronglyMeasurableAtFilter _ _) hq.continuousAt).const_add _
  have hu (x : ℝ) (hx : 0 ≤ x) : ∑ i, ‖f i x‖ ≤ p x := by
    unfold p q
    rw [intervalIntegral.integral_finsetSum (fun i _ => (hc i).norm.intervalIntegrable ..),
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have he := intervalIntegral.norm_integral_le_integral_norm (f:=g i) (μ:=volume) hx
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd i u)
      ((hc i).intervalIntegrable ..)] at he
    linarith [norm_sub_norm_le (f i x) (f i 0)]
  refine (hu _ ht).trans ?_
  simpa [p] using decay hp (fun x hx => (hb x).trans
    (mul_le_mul_of_nonneg_left (hu x hx) hk)) ht

end Charge
end Plaquette
