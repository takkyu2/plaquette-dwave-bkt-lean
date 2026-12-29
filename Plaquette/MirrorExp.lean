module

public import Plaquette.WaveLimit
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Spatial reflection positivity of the full exponential with complex
fugacities on channels of the cut. -/
@[expose] public section
noncomputable section
open Matrix Finset Filter Topology NormedSpace
open scoped Kronecker Matrix.Norms.Operator
namespace Plaquette
namespace Mirror
open Tensor

variable {ι : Type} [DecidableEq ι]

def twin (A : Sq ι) : Field ι := fun _ => liftR (A ⊗ₖ 1 + 1 ⊗ₖ A)
def gate (A : Sq ι) (B : Field ι) (s : ℝ) := wave (1 + s • A) 0 + s • B

omit [DecidableEq ι] in
theorem liftR_smul (a : ℝ) (A : Sq ι) : liftR (a • A) = a • liftR A := by
  ext; simp [Complex.real_smul]

theorem gate_eq (A : Sq ι) (B : Field ι) (x s : ℝ) :
    gate A B s x =
      1 + s • (twin A x + B x) + (s*s) • wave A 0 x := by
  simp only [gate,Pi.add_apply,Pi.smul_apply,unphased,twin,add_kronecker,kronecker_add,
    one_kronecker_one,smul_kronecker,kronecker_smul,liftR_add,liftR_smul,liftR_one,
    smul_add,smul_smul]
  abel

theorem Waves.gate {A : Sq ι} {B : Field ι} (h : Waves ι B) {s : ℝ} (hs : 0 ≤ s) :
    Waves ι (gate A B s) := (Waves.base _ _).add (h.scale hs)

variable [Fintype ι] [Nonempty ι]

def run (A : Sq ι) (B : Field ι) (t : ℝ) : Field ι :=
  fun x => exp (t • (twin A x + B x))

theorem kernel_exp (A : Sq ι) {B : Field ι} (h : Waves ι B) {t : ℝ} (ht : 0 ≤ t) :
    Kernel (run A B t) := by
  refine ⟨fun m => (gate A B (dt m*t))^m,fun m =>
    (h.gate (mul_nonneg (by unfold dt; positivity) ht)).pow m,fun x => ?_⟩
  have hd := (hasDerivAt_id' (0:ℝ)).mul_const t
  have hg : HasDerivAt (fun s : ℝ => gate A B (s*t) x)
      (t • (twin A x + B x)) 0 := by
    simp_rw [gate_eq]
    simpa only [one_mul,zero_mul,mul_zero,add_zero,zero_add,zero_smul]
      using! ((hd.smul_const (twin A x+B x)).const_add (1 : CM (ι × ι))).add
        ((hd.mul hd).smul_const (wave A 0 x))
  simp only [Pi.pow_apply,run]
  exact product_limit hg (by simp [gate_eq])

end Mirror
end Plaquette
