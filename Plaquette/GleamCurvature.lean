module

public import Plaquette.Reflected
public import Plaquette.DyadicCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-! Bound the curvature by a two-sided quadratic comparison. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Gleam
open Matrix Tensor Mirror NormedSpace Filter Topology
open scoped Matrix.Norms.Operator
set_option synthInstance.maxSize 4096
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {g β a t C : ℝ} {K J : Sq ι}

theorem curvature {f : ℝ → ℝ} (hf : Differentiable ℝ f) (hc : 0 ≤ C)
    (h : ∀ x, f x + f (-x) - 2*f 0 ≤ C*x^2) : deriv (deriv f) 0 ≤ C := by
  by_contra! hs
  have hd : DifferentiableAt ℝ (deriv f) 0 := by
    by_contra hn
    rw [deriv_zero_of_not_differentiableAt hn] at hs
    exact hs.not_ge hc
  let q (x : ℝ) := 2*f 0 - f x - f (-x)
  have hq (x : ℝ) : HasDerivAt q (0 - deriv f x - deriv f (-x) * (-1)) x :=
    ((hasDerivAt_const x _).sub (hf x).hasDerivAt).sub
      ((hf (-x)).hasDerivAt.comp x (hasDerivAt_id' x).neg)
  have hq₀ : q 0 = 0 := by simp [q]; ring
  have hq₁ : deriv q 0 = 0 := by rw [(hq 0).deriv]; simp
  have hq₂ : HasDerivAt (deriv q) (-2*deriv (deriv f) 0) 0 := by
    rw [show deriv q = fun x => 0 - deriv f x - deriv f (-x) * (-1) from
      funext fun x => (hq x).deriv]
    have hn : HasDerivAt (deriv f) (deriv (deriv f) 0) (-(0:ℝ)) := by simpa using hd.hasDerivAt
    rw [show -2*deriv (deriv f) 0 =
      0 - deriv (deriv f) 0 - deriv (deriv f) 0 * (-1) * (-1) by ring]
    exact ((hasDerivAt_const (0:ℝ) (0:ℝ)).sub hd.hasDerivAt).sub
      ((hn.comp 0 (hasDerivAt_id' (0:ℝ)).neg).mul_const (-1))
  obtain ⟨u,hu,hl⟩ := Mirror.near_zero (fun x => (hq x).differentiableAt)
    hq₀ hq₁ hq₂ (b:=-C) (by linarith only [hs])
  have ht := hl (u/2) ⟨by linarith only [hu],by linarith only [hu]⟩
  unfold q at ht
  linarith only [ht,h (u/2)]

end Gleam
end Plaquette
