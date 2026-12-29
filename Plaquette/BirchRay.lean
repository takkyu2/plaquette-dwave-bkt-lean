module

public import Plaquette.BirchScalar
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Restricting the analytic tilt to a physical phase. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
open Matrix Tensor Filter Topology
open scoped ContDiff
namespace Birch
set_option synthInstance.maxSize 4096

def ray (f : ℂ → ℂ) (t : ℝ) := (f ((t:ℂ) * Complex.I)).re

theorem ray_limit : Tendsto (fun t : ℝ => (t:ℂ) * Complex.I) (𝓝 0) (𝓝 0) := by
  simpa using (Complex.continuous_ofReal.continuousAt (x:=0)).tendsto.mul_const Complex.I

variable {f : ℂ → ℂ}

theorem ray_analytic (hf : AnalyticAt ℂ f 0) : AnalyticAt ℝ (ray f) 0 := by
  have h : AnalyticAt ℝ (fun t : ℝ => (t:ℂ) * Complex.I) 0 :=
    (Complex.ofRealCLM.analyticAt _).mul analyticAt_const
  exact (Complex.reCLM.analyticAt _).comp ((hf.restrictScalars (𝕜:=ℝ)).comp_of_eq h (by simp))

theorem ray_diff {t : ℝ} (hf : DifferentiableAt ℂ f ((t:ℂ) * Complex.I)) :
    HasDerivAt (ray f) (ray (fun z => deriv f z * Complex.I) t) t := by
  have hd := hf.hasDerivAt.comp (t:ℂ) ((hasDerivAt_id' (t:ℂ)).mul_const Complex.I)
  rw [one_mul] at hd
  exact hd.real_of_complex

theorem ray_zero (hf : AnalyticAt ℂ f 0) (hz : deriv f 0 = 0) :
    deriv (ray f) 0 = 0 := by
  have hh := ray_diff (t:=0) (f:=f) (by simpa using hf.differentiableAt)
  simp [hh.deriv,ray,hz]

theorem ray_second (hf : AnalyticAt ℂ f 0) :
    deriv (deriv (ray f)) 0 = -(deriv (deriv f) 0).re := by
  have hd : deriv (ray f) =ᶠ[𝓝 0] ray (fun z => deriv f z * Complex.I) :=
    (ray_limit.eventually hf.eventually_analyticAt).mono fun _ h => (ray_diff h.differentiableAt).deriv
  have he := ray_diff (t:=0) (f:=fun z => deriv f z * Complex.I)
    (by simpa using hf.deriv.differentiableAt.mul_const Complex.I)
  rw [hd.deriv_eq,he.deriv,ray,Complex.ofReal_zero,zero_mul,
    (hf.deriv.differentiableAt.hasDerivAt.mul_const Complex.I).deriv,mul_assoc,Complex.I_mul_I,
    mul_neg_one,Complex.neg_re]

end Birch
end Plaquette
