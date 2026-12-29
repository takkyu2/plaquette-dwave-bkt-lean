module

public import Plaquette.BirchRay
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Curvature of a logarithmic correction at an even point. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
open Matrix Tensor Filter Topology
open scoped ContDiff
namespace Birch
set_option synthInstance.maxSize 4096

theorem combination {f g : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0)
    (hp : 1 ≤ g 0) (hz : deriv g 0 = 0) (b : ℝ) :
    deriv (deriv (fun t => -f t + b * Real.log (g t))) 0 =
    -deriv (deriv f) 0 + b * (deriv (deriv g) 0 / g 0) := by
  have hn : g 0 ≠ 0 := by linarith
  have hd : deriv (fun t => -f t + b * Real.log (g t)) =ᶠ[𝓝 0]
      fun t => -deriv f t + b * (deriv g t / g t) := by
    filter_upwards [hf.eventually_analyticAt,hg.eventually_analyticAt,
      hg.continuousAt.eventually_ne hn] with t ht he he'
    exact (ht.differentiableAt.hasDerivAt.neg.add
      ((he.differentiableAt.hasDerivAt.log he').const_mul b)).deriv
  have he := (hf.deriv.differentiableAt.hasDerivAt.neg.add
    ((hg.deriv.differentiableAt.hasDerivAt.div hg.differentiableAt.hasDerivAt hn).const_mul b)).deriv
  rw [hd.deriv_eq]
  refine he.trans ?_
  rw [hz]
  field_simp
  ring

theorem small_error {R a : ℝ} {f : ℝ → ℝ} (h : ∀ β : ℝ, 0 < β → |f β - a| ≤ R / β) :
    Tendsto f atTop (𝓝 a) := by
  have hh := (tendsto_const_nhds (x:=R)).div_atTop
    (show Tendsto (fun q : ℝ => q) atTop atTop from tendsto_id)
  have hl : Tendsto (fun t => a - R/t) atTop (𝓝 a) := by
    simpa using (tendsto_const_nhds (x:=a)).sub hh
  have hu : Tendsto (fun t => a + R/t) atTop (𝓝 a) := by
    simpa using (tendsto_const_nhds (x:=a)).add hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    linarith only [(abs_le.mp (h t ht)).1]
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  linarith only [(abs_le.mp (h t ht)).2]

end Birch
end Plaquette
