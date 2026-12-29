module

public import Plaquette.BirchPrice
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The phase curvature commutes with cooling at fixed finite volume. -/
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

theorem Branch.cool [Nonempty ι] (h : Branch A (col x) e u v) (h₀ : A 0 = liftR B)
    (hb : Top B x e) (ha : Differentiable ℂ A) (hp : Physical A)
    (hr : ∀ z, (A z)ᵀ = A (-z)) (hz : TraceEq H A) :
    ∃ C : ℝ, ∀ β : ℝ, 0 < β →
      |deriv (deriv (fun t => price (H t) β)) 0 - (deriv (deriv u) 0).re| ≤ C / β := by
  obtain ⟨C,hC⟩ := h.cauchy h₀ hb ha
  refine ⟨C,fun β hβ => ?_⟩
  have he := h.real_lower hb.complex.norm hp
  have hm := he.self_of_nhds.2 β
  have hh : (fun t => price (H t) β) =ᶠ[𝓝 0]
      fun t => -ray u t + -β⁻¹ * Real.log (ray (scale A u β) t) :=
    he.mono fun t ht => price_eq hz ht.1 β hβ (ht.2 β)
  have hs := scale_analytic ha h.level β
  have hn := ray_zero hs (h.scale_zero hb.complex.norm ha hr β)
  rw [hh.deriv.deriv_eq,combination (ray_analytic h.level) (ray_analytic hs) hm hn,
    ray_second h.level,ray_second hs,neg_neg,add_sub_cancel_left,abs_mul,abs_neg,abs_inv,
    abs_of_pos hβ,abs_div,abs_neg,abs_of_pos (by linarith : 0 < ray (scale A u β) 0),
    ← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right ((div_le_self (abs_nonneg _) hm).trans
    ((Complex.abs_re_le_norm _).trans (hC β hβ.le))) hβ.le

end Birch
end Plaquette
