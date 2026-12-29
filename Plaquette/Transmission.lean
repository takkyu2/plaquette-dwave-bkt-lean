module

public import Plaquette.TwoMarks
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A single-particle commutator reaching the opposite boundary obstructs
vanishing response. Only real half-box dynamics is needed. -/
@[expose] public section
noncomputable section
open Matrix NormedSpace Set Filter Topology
open scoped Matrix.Norms.Operator
namespace Plaquette
namespace Mirror
open Tensor

variable {ι : Type} [DecidableEq ι] [Fintype ι]
    {B : Field ι} {A X Y : Sq ι} {x t p q : ℝ}

def bracket (A X : Sq ι) := A * X - X * A

def path (A X : Sq ι) : ℕ → Sq ι
  | 0 => X
  | n+1 => bracket A (path A X n)

theorem signal_deriv (A X Y : Sq ι) (t s : ℝ) :
    HasDerivAt (signal A X Y t) (signal A (bracket A X) Y t s) s := by
  have h := split_deriv A 0 X Y t s
  simp only [add_zero] at h
  exact (traceLinearMap ι ℝ ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s h

theorem signal_cont (A X Y : Sq ι) (t : ℝ) : Continuous (signal A X Y t) :=
  continuous_iff_continuousAt.mpr fun s => (signal_deriv A X Y t s).continuousAt

theorem derivatives_vanish (ht : 0 < t) (hz : ∀ s ∈ Icc 0 t, signal A X Y t s = 0) (n : ℕ) :
    ∀ s ∈ Icc 0 t, signal A (path A X n) Y t s = 0 := by
  induction n with
  | zero => exact hz
  | succ n ih =>
    refine zero_end ht (signal_cont _ _ _ _) ?_
    intro s hs
    have he : signal A (path A X n) Y t =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with u hu
      exact ih u (Ioo_subset_Icc_self hu)
    exact (signal_deriv A (path A X n) Y t s).unique
      ((hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq he)

theorem anti_vanish (ht : 0 < t) (hz : ∀ s ∈ Icc 0 t, signal A X Y t s = 0) :
    (exp (t • A) * (X*Y + Y*X)).trace = 0 := by
  have hl := hz 0 (left_mem_Icc.mpr ht.le)
  have hr := hz t (right_mem_Icc.mpr ht.le)
  simp only [signal,zero_smul,exp_zero,one_mul,mul_one,sub_zero,sub_self] at hl hr
  rw [mul_add,trace_add,← mul_assoc,hr,zero_add,← mul_assoc,trace_mul_comm,← mul_assoc]
  exact hl

variable [Nonempty ι]

theorem transmission (hA : A.IsSymm) (hB : Waves ι B)
    (hd : Contains B (wave X p)) (he : Contains B (wave Y q))
    (ht : 0 < t) (hne : Real.cos ((p+q)*x) ≠ 1) {n : ℕ} {r : ℝ} (hr : r ≠ 0)
    (hc : path A X n * Y + Y * path A X n = r • 1) :
    0 < defect (run A B t) x := by
  have hp := ((kernel_exp A hB ht.le).cost x).1
  by_contra! hn
  have hz := hn.antisymm hp
  have hh := anti_vanish ht (derivatives_vanish ht
    (fun s hs => dark hB hd he ht hz hne hs) n)
  rw [hc,Matrix.mul_smul,mul_one,trace_smul,smul_eq_mul] at hh
  exact mul_ne_zero hr (exp_trace_pos (hA.smul t)).ne' hh

end Mirror
end Plaquette
