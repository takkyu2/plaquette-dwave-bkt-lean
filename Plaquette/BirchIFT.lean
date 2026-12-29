module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Plaquette.TwoBody
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Holomorphic implicit functions from a directional kernel test in finite dimension. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
open Matrix Tensor Filter Topology
open scoped ContDiff
namespace Birch
set_option synthInstance.maxSize 4096

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] {f : ℂ × E → E} {p : E}

theorem invertible (L : E →L[ℂ] E) (h : ∀ a, L a = 0 → a = 0) :
    L.IsInvertible := by
  have hi : Function.Injective L.toLinearMap := by
    intro x y he
    exact sub_eq_zero.mp (h (x-y) (by rw [map_sub];exact sub_eq_zero.mpr he))
  have hb : Function.Bijective L.toLinearMap := ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  exact ⟨(LinearEquiv.ofBijective _ hb).toContinuousLinearEquiv,rfl⟩

theorem solve (hf : ContDiffAt ℂ ω f (0,p))
    (h : ∀ x, HasDerivAt (fun t : ℂ => f (0,p+t • x)) 0 0 → x = 0) :
    ∃ g : ℂ → E, g 0 = p ∧ AnalyticAt ℂ g 0 ∧
      ∀ᶠ t in 𝓝 (0:ℂ), f (t,g t) = f (0,p) := by
  let := FiniteDimensional.completeSpace ℂ E
  have hn : (ω : ℕ∞ω) ≠ 0 := by simp
  have hi : (fderiv ℂ f (0,p) ∘L ContinuousLinearMap.inr ℂ ℂ E).IsInvertible := by
    apply invertible
    intro x hx
    apply h
    have hp : HasDerivAt (fun t : ℂ => ((0:ℂ),p+t • x)) (0,x) 0 := by
      refine (hasDerivAt_const _ _).prodMk ?_
      simpa using (((hasDerivAt_id' (0:ℂ)).smul_const x).const_add p)
    have hd := (hf.differentiableAt hn).hasFDerivAt.comp_hasDerivAt_of_eq 0 hp (by simp)
    change fderiv ℂ f (0,p) (0,x) = 0 at hx
    rw [hx] at hd
    exact hd
  exact ⟨_,hf.implicitFunction_apply_self hn hi,(hf.contDiffAt_implicitFunction hn hi).analyticAt,
    hf.eventually_apply_implicitFunction hn hi⟩

end Birch
end Plaquette
