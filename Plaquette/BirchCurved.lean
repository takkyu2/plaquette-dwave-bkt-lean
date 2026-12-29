module

public import Plaquette.BirchCool
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Analytic ground-state energy and the zero-temperature helicity modulus. -/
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


variable {κ : Type} [Fintype κ] [DecidableEq κ] {H : ℝ → CM κ}

def Curved (H : ℝ → CM κ) :=
  ∃ E : ℝ → ℝ, (∀ t, Lowest (H t) (E t) ∧ Tendsto (price (H t)) atTop (𝓝 (E t))) ∧
    AnalyticAt ℝ E 0 ∧ HasDerivAt E 0 0 ∧ HasDerivAt (deriv E) (deriv (deriv E) 0) 0 ∧
    0 < deriv (deriv E) 0 ∧
    Tendsto (fun β => deriv (deriv (fun t => price (H t) β)) 0) atTop (𝓝 (deriv (deriv E) 0)) ∧
    ∃ C : ℝ, ∀ β : ℝ, 0 < β →
      |deriv (deriv (fun t => price (H t) β)) 0 - deriv (deriv E) 0| ≤ C / β

theorem Branch.curved [Nonempty ι] [Nonempty κ] (h : Branch A (col x) e u v)
    (h₀ : A 0 = liftR B) (hb : Top B x e) (ha : Differentiable ℂ A) (hp : Physical A)
    (hr : ∀ z, (A z)ᵀ = A (-z)) (hz : TraceEq H A)
    (hH : ∀ t, (H t).IsHermitian) (hu : 0 < (deriv (deriv u) 0).re) : Curved H := by
  choose E hE using fun t => bottom (hH t)
  have he (t) := limit (hH t) (hE t)
  have hm : E =ᶠ[𝓝 0] fun t => -ray u t := (h.low h₀ hb ha hp hz).mono
    fun t ht => tendsto_nhds_unique (he t) ht
  have hd := ray_analytic h.level
  have hl : AnalyticAt ℝ E 0 := hd.neg.congr hm.symm
  have h₁ : deriv E 0 = 0 := by
    refine hm.deriv_eq.trans (hd.differentiableAt.hasDerivAt.neg.deriv.trans ?_)
    rw [ray_zero h.level (h.first_zero hb.complex.norm hr),neg_zero]
  have h₂ : deriv (deriv E) 0 = (deriv (deriv u) 0).re := by
    have hh : deriv E =ᶠ[𝓝 0] fun t => -deriv (ray u) t :=
      hm.deriv.trans (hd.eventually_analyticAt.mono fun t ht => ht.differentiableAt.hasDerivAt.neg.deriv)
    refine hh.deriv_eq.trans (hd.deriv.differentiableAt.hasDerivAt.neg.deriv.trans ?_)
    rw [ray_second h.level,neg_neg]
  refine ⟨E,fun t => ⟨hE t,he t⟩,hl,by simpa only [h₁] using hl.differentiableAt.hasDerivAt,
    hl.deriv.differentiableAt.hasDerivAt,?_,?_,?_⟩
  · rwa [h₂]
  · rw [h₂]
    obtain ⟨C,hC⟩ := h.cool h₀ hb ha hp hr hz
    exact small_error hC
  rw [h₂]
  exact h.cool h₀ hb ha hp hr hz

end Birch
end Plaquette
