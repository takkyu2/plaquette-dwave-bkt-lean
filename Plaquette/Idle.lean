module

public import Plaquette.MirrorExp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Ring

/-! With all crossing terms removed, thermal propagation is the square
of the half propagation. The time parameter can be arbitrary. -/
@[expose] public section
noncomputable section
open Matrix Finset NormedSpace
open scoped Kronecker Matrix.Norms.Operator

namespace Plaquette
namespace Mirror
open Tensor
variable {ι : Type} [DecidableEq ι] [Fintype ι]

def padRight : Sq ι →ₐ[ℝ] Sq (ι × ι) := AlgHom.ofLinearMap
  { toFun := fun A => (1 : Sq ι) ⊗ₖ A
    map_add' := fun _ _ => kronecker_add _ _ _
    map_smul' := fun _ _ => kronecker_smul _ _ _ }
  one_kronecker_one
  (fun A B => by
    change (1 : Sq ι) ⊗ₖ (A * B) = (1 ⊗ₖ A) * (1 ⊗ₖ B)
    rw [← mul_kronecker_mul,one_mul])

theorem pair_commute (A B : Sq ι) : Commute (pad ι A) (padRight B) := by
  change (A ⊗ₖ (1 : Sq ι)) * (1 ⊗ₖ B) = (1 ⊗ₖ B) * (A ⊗ₖ 1)
  rw [← mul_kronecker_mul,← mul_kronecker_mul,one_mul,mul_one,one_mul,mul_one]

theorem split_exp (A B : Sq ι) :
    exp (A ⊗ₖ 1 + 1 ⊗ₖ B) = exp A ⊗ₖ exp B := by
  change exp (pad ι A + padRight B) = _
  have hl : Continuous (pad (ι := ι) ι) := (pad ι).toLinearMap.continuous_of_finiteDimensional
  have hr : Continuous (padRight (ι := ι)) := padRight.toLinearMap.continuous_of_finiteDimensional
  refine (exp_add_of_commute (pair_commute A B)).trans ?_
  refine (congrArg₂ (· * ·) (map_exp _ hl A).symm (map_exp _ hr B).symm).trans ?_
  change (exp A ⊗ₖ (1 : Sq ι)) * (1 ⊗ₖ exp B) = _
  rw [← mul_kronecker_mul,mul_one,one_mul]

theorem time_zero (A : Sq ι) (B : Field ι) : run A B 0 = 1 := by
  funext x
  simp [run]

theorem idle (A : Sq ι) (t : ℝ) : run A 0 t = wave (exp (t • A)) 0 := by
  funext x
  simp only [run,twin,Pi.zero_apply,add_zero,unphased,← liftR_smul,
    ← liftR_exp,smul_add]
  rw [← smul_kronecker t A,← kronecker_smul t 1 A,split_exp]

end Mirror
end Plaquette
