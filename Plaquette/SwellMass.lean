module

public import Plaquette.SwellSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Uniform two-axis cost of moving both charges anywhere on the original torus. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Horizon
open Filter Topology Harmonic Test Height Coarse.Background
open Coarse hiding square
variable {n d m k : ℕ} {u w : Winding} {U V ε a z : ℝ}

open PairLimit Coarse.Choices
variable {K M p α b t L : ℝ} {x y : Site n} {i : Bool}

theorem translated (hK : 1000 ≤ K) (x y : Site n) (i : Bool) :
    shift_range K (Flux.chart i y - Flux.chart i x) := by
  obtain ⟨ha,hb⟩ := chart_band i x
  obtain ⟨ha',hb'⟩ := chart_band i y
  exact interval_shift hK (abs_le.mpr ⟨by linarith,by linarith⟩)

theorem mass_near (hK : 1000 ≤ K) (x y : Site n) :
    997/1000 * theta K^2 ≤ mass K x y ∧ mass K x y ≤ 1005/1000 * theta K^2 := by
  obtain ⟨s,hs,h₁,h₂⟩ := translated hK x y false
  obtain ⟨t,ht,h₃,h₄⟩ := translated hK x y true
  have hv : HasSum (wind K x y) (s*t) := by
    have hh := hs.mul ht (summable_mul_of_summable_norm hs.summable.norm ht.summable.norm)
    refine ((view false).hasSum_iff.mpr hh).congr_fun fun m => ?_
    simp only [Function.comp_apply,view,Equiv.coe_fn_mk,Bool.not_false,wind,Fintype.sum_bool,
      Height.drift,displaced,bell,← Real.exp_add]
    congr 1
    ring
  rw [mass,profile,all_pairs,hv.tsum_eq]
  have hp := theta_pos (K:=K) (by linarith)
  have hu : 0 ≤ 999/1000*theta K := by positivity
  constructor
  · refine le_trans ?_ (mul_le_mul h₁ h₃ hu (hu.trans h₁))
    nlinarith only [sq_nonneg (theta K)]
  refine le_trans (mul_le_mul h₂ h₄ (hu.trans h₃) (by positivity)) ?_
  nlinarith only [sq_nonneg (theta K)]

end Horizon
end Plaquette
