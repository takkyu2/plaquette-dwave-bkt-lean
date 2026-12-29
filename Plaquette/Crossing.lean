module

public import Plaquette.Idle
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! If a reflection-positive cost vanishes, marking any one crossing
at any specified time also gives zero. This is a derivative of a
monotone scalar function. -/
@[expose] public section
noncomputable section
open Matrix Finset NormedSpace Set Filter Topology
open scoped Kronecker Matrix.Norms.Operator

namespace Plaquette
namespace Mirror
open Tensor
variable {ι : Type} [DecidableEq ι] [Fintype ι] [Nonempty ι]

theorem split_deriv {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    (A B X Y : R) (t s : ℝ) :
    HasDerivAt (fun u => exp (u • (A+B)) * X * exp ((t-u) • A) * Y)
      (exp (s • (A+B)) * ((A+B)*X-X*A) * exp ((t-s) • A) * Y) s := by
  have hl := (hasDerivAt_exp_smul_const (A+B) s).mul_const X
  have hr := (hasDerivAt_exp_smul_const' A (t-s)).scomp s ((hasDerivAt_id' s).const_sub t)
  have hd := (hl.mul hr).mul_const Y
  convert hd using 1
  · rfl
  simp only [Function.comp_apply,neg_smul,one_smul,mul_neg,neg_mul,mul_sub,sub_mul,mul_assoc,add_mul]
  abel

def stage (A : Sq ι) (B F : Field ι) (t s : ℝ) :=
  run A B s * run A 0 (t-s) * F

def mark (A : Sq ι) (B F D : Field ι) (t s : ℝ) :=
  run A B s * D * run A 0 (t-s) * F

variable (A : Sq ι) (B F : Field ι) (t s x : ℝ)

omit [Nonempty ι] in
theorem stage_deriv :
    HasDerivAt (fun u => stage A B F t u x) (mark A B F B t s x) s := by
  simp only [stage,mark,Pi.mul_apply,run,Pi.zero_apply,add_zero]
  simpa only [mul_one,one_mul,add_sub_cancel_left]
    using! split_deriv (twin A x) (B x) 1 (F x) t s

omit [DecidableEq ι] [Nonempty ι] in
theorem re_trace {f : ℝ → CM ι} {a : CM ι} {s : ℝ} (h : HasDerivAt f a s) :
    HasDerivAt (fun u => (f u).trace.re) a.trace.re s := by
  let l := (traceLinearMap ι ℝ ℂ).toContinuousLinearMap
  exact (Complex.reCLM.comp l).hasFDerivAt.comp_hasDerivAt s h

omit [Nonempty ι] in
theorem defect_deriv :
    HasDerivAt (fun u => defect (stage A B F t u) x) (defect (mark A B F B t s) x) s :=
  (re_trace (stage_deriv A B F t s 0)).sub (re_trace (stage_deriv A B F t s x))

variable {B F t s}

theorem stage_kernel (hB : Waves ι B) (hF : Kernel F) (hs : s ∈ Icc 0 t) :
    Kernel (stage A B F t s) :=
  ((kernel_exp A hB hs.1).mul (kernel_exp A Waves.zero (sub_nonneg.mpr hs.2))).mul hF

theorem mark_kernel (hB : Waves ι B) (hF : Kernel F) {D : Field ι} (hD : Waves ι D)
    (hs : s ∈ Icc 0 t) : Kernel (mark A B F D t s) :=
  (((kernel_exp A hB hs.1).mul (Kernel.base hD)).mul
    (kernel_exp A Waves.zero (sub_nonneg.mpr hs.2))).mul hF

theorem vanishing (hB : Waves ι B) (hF : Kernel F)
    (hz : defect (run A B t * F) x = 0) (hs : s ∈ Icc 0 t) :
    defect (stage A B F t s) x = 0 := by
  have hd := fun u => defect_deriv A B F t u x
  have hm : MonotoneOn (fun u => defect (stage A B F t u) x) (Icc 0 t) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun u _ => (hd u).continuousAt.continuousWithinAt)
      (fun u _ => (hd u).hasDerivWithinAt)
      (fun u hu => ((mark_kernel A hB hF hB (interior_subset hu)).cost x).1)
  have ht := hm hs (right_mem_Icc.mpr (hs.1.trans hs.2)) hs.2
  simp only [stage,sub_self,time_zero,mul_one,hz] at ht
  exact ht.antisymm ((stage_kernel A hB hF hs).cost x).1

theorem marked_zero (hB : Waves ι B) (hF : Kernel F)
    (hz : defect (run A B t * F) x = 0) (hs : s ∈ Ioo 0 t) :
    defect (mark A B F B t s) x = 0 := by
  have h : (fun u => defect (stage A B F t u) x) =ᶠ[𝓝 s] fun _ => 0 := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with u hu
    exact vanishing A x hB hF hz (Ioo_subset_Icc_self hu)
  exact (defect_deriv A B F t s x).unique ((hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq h)

end Mirror
end Plaquette
