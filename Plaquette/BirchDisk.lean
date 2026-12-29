module

public import Plaquette.BirchCompact
public import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Cauchy estimates for the heat trace after extracting the analytic leading eigenvalue. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
open Matrix Tensor Filter Topology
open scoped ContDiff
namespace Birch
set_option synthInstance.maxSize 4096

variable {ι : Type} [Fintype ι] {B C D : Sq ι} {x : ι → ℝ} {e : ℝ}

open NormedSpace
open scoped Matrix.Norms.Operator
variable [DecidableEq ι]

variable {A : ℂ → CM ι} {u : ℂ → ℂ} {v : ℂ → ι → ℂ}

open Metric

def scale (A : ℂ → CM ι) (u : ℂ → ℂ) (β : ℝ) (z : ℂ) :=
  (exp (β • centered A u z)).trace

theorem Branch.uniform [Nonempty ι] (h : Branch A (col x) e u v)
    (h₀ : A 0 = liftR B) (hb : Top B x e) (ha : Differentiable ℂ A) :
    ∃ R : ℝ, ∀ᶠ z in 𝓝 (0:ℂ), ∀ β : ℝ, 0 ≤ β → ‖scale A u β z‖ ≤ R := by
  have hm : ContinuousAt (centered A u) 0 :=
    ha.continuous.continuousAt.sub (h.level.continuousAt.smul continuousAt_const)
  have hp : ContinuousAt (proj x v) 0 := by
    have hc : Continuous (fun y : ι → ℂ =>
        (↑(x ⬝ᵥ x):ℂ)⁻¹ • vecMulVec y (col x)) := by
      apply continuous_matrix
      intro i j
      simp only [Matrix.smul_apply,vecMulVec_apply]
      fun_prop
    exact hc.continuousAt.comp h.column.continuousAt
  exact short_disk hm hp (vanishing h) (reduced_limit h h₀ hb)

theorem scale_diff [Nonempty ι] (ha : Differentiable ℂ A)
    {z : ℂ} (hu : AnalyticAt ℂ u z) (β : ℝ) :
    DifferentiableAt ℂ (scale A u β) z := by
  have hx : DifferentiableAt ℂ (centered A u) z :=
    (ha z).sub (hu.differentiableAt.smul (differentiableAt_const (1:CM ι)))
  have hp : Differentiable ℂ (exp : CM ι → CM ι) :=
    fun a => (exp_analytic (𝕂 := ℂ) a).differentiableAt
  exact (traceLinearMap ι ℂ ℂ).toContinuousLinearMap.differentiable.differentiableAt.comp z
    (hp.differentiableAt.comp z (hx.const_smul β))

theorem Branch.cauchy [Nonempty ι] (h : Branch A (col x) e u v)
    (h₀ : A 0 = liftR B) (hb : Top B x e) (ha : Differentiable ℂ A) :
    ∃ C : ℝ, ∀ β : ℝ, 0 ≤ β → ‖deriv (deriv (scale A u β)) 0‖ ≤ C := by
  obtain ⟨R,hR⟩ := h.uniform h₀ hb ha
  obtain ⟨r,hr,hh⟩ := nhds_basis_closedBall.mem_iff.mp (hR.and h.level.eventually_analyticAt)
  refine ⟨(↑(Nat.factorial 2):ℝ) * R / r^2,fun β hβ => ?_⟩
  have hd : DifferentiableOn ℂ (scale A u β) (closedBall 0 r) :=
    fun z hz => (scale_diff ha (hh hz).2 β).differentiableWithinAt
  have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 hr
    (hd.diffContOnCl_ball (Set.Subset.refl _)) (fun _ hz => (hh (sphere_subset_closedBall hz)).1 β hβ)
  rwa [iteratedDeriv_succ,iteratedDeriv_one] at hc

end Birch
end Plaquette
