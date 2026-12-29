module

public import Plaquette.ParallelPair
public import Plaquette.ProductLimit
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Limits of reflection kernels are tested at arbitrary fixed angles.
The dyadic finite-angle inequality survives the limit. -/
@[expose] public section
noncomputable section
open Matrix Finset Filter Topology NormedSpace
open scoped Kronecker Matrix.Norms.Operator
namespace Plaquette
namespace Mirror
open Tensor

variable {ι : Type} [Fintype ι]

def read (F : Field ι) (x : ℝ) := (F x).trace.re
def defect (F : Field ι) (x : ℝ) := read F 0 - read F x

theorem read_wave (A : Sq ι) (k x : ℝ) :
    read (wave A k) x = Real.cos (k*x) * A.trace^2 := by
  simp [read,wave,trace_smul,liftR_trace,trace_kronecker,phase,Complex.exp_re,sq]

theorem defect_wave (A : Sq ι) (k x : ℝ) :
    defect (wave A k) x = (1 - Real.cos (k*x)) * A.trace^2 := by
  simp [defect,read_wave,sub_mul]

theorem defect_add (F G : Field ι) (x : ℝ) :
    defect (F+G) x = defect F x + defect G x := by
  simp only [defect,read,Pi.add_apply,trace_add,Complex.add_re]
  ring

theorem defect_scale (a : ℝ) (F : Field ι) (x : ℝ) :
    defect (a • F) x = a * defect F x := by
  simp [defect,read,trace_smul,Complex.real_smul,mul_sub]

theorem Waves.cost {F : Field ι} (h : Waves ι F) (x : ℝ) :
    0 ≤ defect F x ∧ defect F (2*x) ≤ 4 * defect F x := by
  induction h with
  | base A k =>
    rw [defect_wave,defect_wave,show k*(2*x) = 2*(k*x) by ring,Real.cos_two_mul]
    refine ⟨mul_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (sq_nonneg _),?_⟩
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (1-Real.cos (k*x))]) (sq_nonneg _)
  | add _ _ h₁ h₂ =>
    rw [defect_add,defect_add,mul_add]
    exact ⟨add_nonneg h₁.1 h₂.1,add_le_add h₁.2 h₂.2⟩
  | scale ha _ ih =>
    rw [defect_scale,defect_scale,mul_left_comm 4]
    exact ⟨mul_nonneg ha ih.1,mul_le_mul_of_nonneg_left ih.2 ha⟩

theorem Waves.nonneg {F : Field ι} (h : Waves ι F) : 0 ≤ read F 0 := by
  induction h with
  | base A k => simp [read_wave,sq_nonneg]
  | add _ _ h₁ h₂ =>
    simp only [read,Pi.add_apply,trace_add,Complex.add_re]; exact add_nonneg h₁ h₂
  | scale ha _ ih =>
    simp only [read,Pi.smul_apply,trace_smul,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact mul_nonneg ha ih

def Kernel (F : Field ι) : Prop :=
  ∃ f : ℕ → Field ι, (∀ m, Waves ι (f m)) ∧ ∀ x, Tendsto (fun m => f m x) atTop (𝓝 (F x))

namespace Kernel

variable {F G : Field ι}

omit [Fintype ι] in
theorem base (h : Waves ι F) : Kernel F := ⟨fun _ => F,fun _ => h,fun _ => tendsto_const_nhds⟩

theorem mul (h : Kernel F) (g : Kernel G) : Kernel (F*G) := by
  obtain ⟨f,hf,hh⟩ := h
  obtain ⟨g,hg,gg⟩ := g
  exact ⟨fun m => f m * g m,fun m => (hf m).mul (hg m),fun x => (hh x).mul (gg x)⟩

theorem limit {f : ℕ → Field ι} (h : ∀ x, Tendsto (fun m => f m x) atTop (𝓝 (F x))) (x : ℝ) :
    Tendsto (fun m => read (f m) x) atTop (𝓝 (read F x)) :=
  (Complex.continuous_re.comp (continuous_id (X := CM (ι × ι))).matrix_trace).continuousAt.tendsto.comp
    (h x)

theorem cost (h : Kernel F) (x : ℝ) :
    0 ≤ defect F x ∧ defect F (2*x) ≤ 4 * defect F x := by
  obtain ⟨f,hf,hl⟩ := h
  have ht (t : ℝ) : Tendsto (fun m => defect (f m) t) atTop (𝓝 (defect F t)) :=
    (limit hl 0).sub (limit hl t)
  exact ⟨ge_of_tendsto' (ht x) fun m => ((hf m).cost x).1,
    le_of_tendsto_of_tendsto' (ht _) ((ht x).const_mul 4) fun m => ((hf m).cost x).2⟩

theorem nonneg (h : Kernel F) : 0 ≤ read F 0 := by
  obtain ⟨f,hf,hl⟩ := h
  exact ge_of_tendsto' (limit hl 0) fun m => (hf m).nonneg

end Kernel
end Mirror
end Plaquette
