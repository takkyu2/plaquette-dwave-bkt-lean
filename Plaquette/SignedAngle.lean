module

public import Plaquette.Signed
public import Plaquette.ComplexBounds
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The same signed permutation also conjugates the matrices twisted
by a complex phase. -/
@[expose] public section
noncomputable section
open Matrix Finset NormedSpace
open scoped Matrix.Norms.Operator
namespace Plaquette
namespace Signed
open Tensor

variable {ι κ : Type} (s : Signed ι κ)

def rotate (A : CM ι) : CM κ :=
  Matrix.of fun i j => (s.phase (s.perm.symm i) : ℂ) * s.phase (s.perm.symm j) *
    A (s.perm.symm i) (s.perm.symm j)

theorem rot_entry (A : CM ι) (i j : ι) : s.rotate A (s.perm i) (s.perm j) =
    (s.phase i : ℂ) * s.phase j * A i j := by simp [rotate]

theorem rot_ext {A B : CM κ} (h : ∀ i j, A (s.perm i) (s.perm j) = B (s.perm i) (s.perm j)) :
    A = B := Matrix.ext fun i j => by simpa using h (s.perm.symm i) (s.perm.symm j)

theorem rot_sq (i : ι) : (s.phase i : ℂ) * s.phase i = 1 := by
  rw [← Complex.ofReal_mul,s.sq,Complex.ofReal_one]

variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [Fintype ι] [Fintype κ] in
theorem rot_one : s.rotate 1 = 1 := by
  apply s.rot_ext
  intro i j
  simp only [rot_entry,Matrix.one_apply,s.perm.injective.eq_iff]
  split
  · subst j; simp [rot_sq]
  · exact mul_zero _

omit [DecidableEq ι] [DecidableEq κ] in
theorem rot_mul (A B : CM ι) : s.rotate (A*B) = s.rotate A * s.rotate B := by
  apply s.rot_ext
  intro i j
  rw [rot_entry,Matrix.mul_apply,Matrix.mul_apply,← Equiv.sum_comp s.perm,Finset.mul_sum]
  apply sum_congr rfl
  intro k _
  rw [rot_entry,rot_entry]
  linear_combination -((s.phase i : ℂ) * s.phase j * A i k * B k j) * s.rot_sq k

def pushC : CM ι →ₐ[ℂ] CM κ := AlgHom.ofLinearMap
  { toFun := s.rotate
    map_add' := by
      intro A B
      apply s.rot_ext
      intro i j
      rw [rot_entry,Matrix.add_apply,Matrix.add_apply,rot_entry,rot_entry,mul_add]
    map_smul' := by
      intro z A
      apply s.rot_ext
      intro i j
      change s.rotate (z • A) _ _ = (z • s.rotate A) _ _
      rw [rot_entry,Matrix.smul_apply,Matrix.smul_apply,rot_entry,smul_eq_mul,smul_eq_mul]
      ring }
  s.rot_one s.rot_mul

theorem real (A : Sq ι) : s.pushC (liftR A) = liftR (s.push A) := by
  apply s.rot_ext
  intro i j
  change s.rotate (liftR A) _ _ = (s.conjugate A (s.perm i) (s.perm j) : ℂ)
  rw [rot_entry,entry,Complex.ofReal_mul,Complex.ofReal_mul]
  rfl

theorem scale (x : ℝ) (A : CM ι) : s.pushC (x • A) = x • s.pushC A := by
  ext i j
  change s.rotate (x • A) i j = (x • s.rotate A) i j
  simp only [rotate,of_apply,Matrix.smul_apply,Complex.real_smul]
  ring

theorem traceC (A : CM ι) : (s.pushC A).trace = A.trace := by
  change (s.rotate A).trace = _
  simp only [trace,diag_apply]
  rw [← Equiv.sum_comp s.perm]
  exact sum_congr rfl fun _ _ => by rw [rot_entry,rot_sq,one_mul]

theorem traceR (A : Sq ι) : (s.push A).trace = A.trace := by
  change (s.conjugate A).trace = _
  simp only [trace,diag_apply]
  rw [← Equiv.sum_comp s.perm]
  exact sum_congr rfl fun _ _ => by rw [entry,s.sq,one_mul]

theorem pushC_exp (A : CM ι) : s.pushC (exp A) = exp (s.pushC A) :=
  map_exp s.pushC s.pushC.toLinearMap.continuous_of_finiteDimensional A

theorem push_exp (A : Sq ι) : s.push (exp A) = exp (s.push A) :=
  map_exp s.push s.push.toLinearMap.continuous_of_finiteDimensional A

end Signed
end Plaquette
