module

public import Plaquette.BirchRay
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Symmetry and positivity of the normalized phase trace. -/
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


theorem scale_analytic [Nonempty ι] (ha : Differentiable ℂ A) (hu : AnalyticAt ℂ u 0) (β : ℝ) :
    AnalyticAt ℂ (scale A u β) 0 := by
  obtain ⟨s,hs,ho,h₀⟩ := mem_nhds_iff.mp hu.eventually_analyticAt
  have hd : DifferentiableOn ℂ (scale A u β) s :=
    fun z hz => (scale_diff ha (hs hz) β).differentiableWithinAt
  exact hd.analyticOnNhd ho 0 h₀

theorem Branch.scale_zero [Nonempty ι] (h : Branch A (col x) e u v)
    (hx : col x ⬝ᵥ col x ≠ 0) (ha : Differentiable ℂ A)
    (hr : ∀ z, (A z)ᵀ = A (-z)) (β : ℝ) : deriv (scale A u β) 0 = 0 := by
  have hh : (fun z => scale A u β (-z)) =ᶠ[𝓝 0] scale A u β := by
    filter_upwards [h.even hx hr] with z hz
    change u (-z) = u z at hz
    unfold scale centered
    rw [← hr,hz,← trace_transpose (NormedSpace.exp (β • (A z - u z • 1))),
      ← Matrix.exp_transpose,transpose_smul,transpose_sub,transpose_smul,transpose_one]
  have hu := (scale_analytic ha h.level β).differentiableAt.hasDerivAt
  have hd := hu.comp_of_eq (0:ℂ) (hasDerivAt_id' (0:ℂ)).neg (by simp)
  have he := hh.deriv_eq
  rw [show deriv (fun z => scale A u β (-z)) 0 = _ from hd.deriv,mul_neg_one] at he
  exact neg_eq_self.mp he

def Physical (A : ℂ → CM ι) := ∀ t : ℝ, (A ((t:ℂ) * Complex.I)).IsHermitian

theorem Branch.real_lower (h : Branch A (col x) e u v) (hx : col x ⬝ᵥ col x ≠ 0)
    (hp : Physical A) : ∀ᶠ t : ℝ in 𝓝 (0:ℝ), u ((t:ℂ)*Complex.I) = ↑(ray u t) ∧
      ∀ β : ℝ, 1 ≤ ray (scale A u β) t := by
  filter_upwards [ray_limit.eventually h.fixed,ray_limit.eventually h.eig] with t ht he
  have hn : v ((t:ℂ) * Complex.I) ≠ 0 := by
    intro hz
    rw [hz,dotProduct_zero] at ht
    exact hx ht.symm
  exact lower (hp t) hn he

end Birch
end Plaquette
