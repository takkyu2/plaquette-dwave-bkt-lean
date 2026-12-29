module

public import Plaquette.BirchRoot
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Complex derivatives through second order in an unscaled external parameter. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
open Matrix Tensor Filter Topology
open scoped ContDiff
namespace Birch
set_option synthInstance.maxSize 4096

variable {f g : ℂ → ℂ} {x a b y c d : ℂ}

structure Jet (f : ℂ → ℂ) (x a b : ℂ) : Prop where
  ana : AnalyticAt ℂ f 0
  base : f 0 = x
  first : deriv f 0 = a
  second : deriv (deriv f) 0 = b

theorem analytic (hf : AnalyticAt ℂ f 0) : Jet f (f 0) (deriv f 0) (deriv (deriv f) 0) :=
  ⟨hf,rfl,rfl,rfl⟩

theorem Jet.const (x : ℂ) : Jet (fun _ => x) x 0 0 := by
  exact ⟨analyticAt_const,rfl,by simp,by simp⟩

theorem Jet.add (hf : Jet f x a b) (hg : Jet g y c d) :
    Jet (fun z => f z + g z) (x+y) (a+c) (b+d) := by
  have he : deriv (fun z => f z + g z) =ᶠ[𝓝 0] fun z => deriv f z + deriv g z := by
    filter_upwards [hf.ana.eventually_analyticAt,hg.ana.eventually_analyticAt] with z hu hv
    exact (hu.differentiableAt.hasDerivAt.add hv.differentiableAt.hasDerivAt).deriv
  refine ⟨hf.ana.add hg.ana,by rw [hf.base,hg.base],?_,?_⟩
  · exact he.eq_of_nhds.trans (congrArg₂ (·+·) hf.first hg.first)
  exact he.deriv_eq.trans ((hf.ana.deriv.differentiableAt.hasDerivAt.add
    hg.ana.deriv.differentiableAt.hasDerivAt).deriv.trans (congrArg₂ (·+·) hf.second hg.second))

theorem Jet.mul (hf : Jet f x a b) (hg : Jet g y c d) :
    Jet (fun z => f z * g z) (x*y) (a*y+x*c) (b*y+2*a*c+x*d) := by
  have he : deriv (fun z => f z * g z) =ᶠ[𝓝 0] fun z => deriv f z*g z + f z*deriv g z := by
    filter_upwards [hf.ana.eventually_analyticAt,hg.ana.eventually_analyticAt] with z hu hv
    exact (hu.differentiableAt.hasDerivAt.mul hv.differentiableAt.hasDerivAt).deriv
  refine ⟨hf.ana.mul hg.ana,by rw [hf.base,hg.base],?_,?_⟩
  · rw [he.eq_of_nhds,hf.first,hg.first,hf.base,hg.base]
  refine he.deriv_eq.trans (((hf.ana.deriv.differentiableAt.hasDerivAt.mul
    hg.ana.differentiableAt.hasDerivAt).add (hf.ana.differentiableAt.hasDerivAt.mul
    hg.ana.deriv.differentiableAt.hasDerivAt)).deriv.trans ?_)
  rw [hf.second,hg.second,
    hf.first,hg.first,hf.base,hg.base]
  ring

end Birch
end Plaquette
