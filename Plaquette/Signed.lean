module

public import Plaquette.Forms
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! A signed permutation of an orthonormal basis. The sign is indexed by
the source. We need both the induced algebra homomorphism and its action
on real quadratic forms. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open Tensor

structure Signed (ι κ : Type) where
  perm : ι ≃ κ
  phase : ι → ℝ
  sq : ∀ i, phase i * phase i = 1

namespace Signed

variable {ι κ : Type} (s : Signed ι κ)

def conjugate (A : Sq ι) : Sq κ :=
  Matrix.of fun i j => s.phase (s.perm.symm i) * s.phase (s.perm.symm j) *
    A (s.perm.symm i) (s.perm.symm j)

theorem entry (A : Sq ι) (i j : ι) : s.conjugate A (s.perm i) (s.perm j) =
    s.phase i * s.phase j * A i j := by simp [conjugate]

theorem ext {A B : Sq κ} (h : ∀ i j, A (s.perm i) (s.perm j) = B (s.perm i) (s.perm j)) :
    A = B := Matrix.ext fun i j => by simpa using h (s.perm.symm i) (s.perm.symm j)

theorem injective : Function.Injective s.conjugate := by
  intro A B h
  ext i j
  have hn (k : ι) : s.phase k ≠ 0 := by
    intro he
    simpa [he] using s.sq k
  have he := congrFun (congrFun h (s.perm i)) (s.perm j)
  rw [entry,entry] at he
  exact mul_left_cancel₀ (mul_ne_zero (hn i) (hn j)) he

theorem transpose (A : Sq ι) : s.conjugate Aᵀ = (s.conjugate A)ᵀ := by
  apply s.ext
  intro i j
  rw [entry,transpose_apply,transpose_apply,entry,mul_comm (s.phase i)]

variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [Fintype ι] [Fintype κ] in
theorem unit : s.conjugate 1 = 1 := by
  apply s.ext
  intro i j
  simp only [entry,Matrix.one_apply,s.perm.injective.eq_iff]
  split
  · subst j; simp [s.sq]
  · exact mul_zero _

omit [DecidableEq ι] [DecidableEq κ] in
theorem mul (A B : Sq ι) :
    s.conjugate (A * B) = s.conjugate A * s.conjugate B := by
  apply s.ext
  intro i j
  rw [entry,Matrix.mul_apply,Matrix.mul_apply,← Equiv.sum_comp s.perm,Finset.mul_sum]
  apply sum_congr rfl
  intro k _
  rw [entry,entry]
  linear_combination -(s.phase i * s.phase j * A i k * B k j) * s.sq k

def push : Sq ι →ₐ[ℝ] Sq κ := AlgHom.ofLinearMap
  { toFun := s.conjugate
    map_add' := by
      intro A B
      apply s.ext
      intro i j
      rw [entry,Matrix.add_apply,Matrix.add_apply,entry,entry,mul_add]
    map_smul' := by
      intro r A
      apply s.ext
      intro i j
      change s.conjugate (r • A) _ _ = (r • s.conjugate A) _ _
      rw [entry,Matrix.smul_apply,Matrix.smul_apply,entry,smul_eq_mul,smul_eq_mul]
      ring }
  s.unit s.mul

theorem push_transpose (A : Sq ι) : s.push Aᵀ = (s.push A)ᵀ := s.transpose A

def pull (x : κ → ℝ) (i : ι) := s.phase i * x (s.perm i)

theorem quad (A : Sq ι) (x : κ → ℝ) :
    x ⬝ᵥ (s.push A *ᵥ x) = s.pull x ⬝ᵥ (A *ᵥ s.pull x) := by
  change x ⬝ᵥ (s.conjugate A *ᵥ x) = _
  simp only [mulVec,dotProduct]
  rw [← Equiv.sum_comp s.perm]
  apply sum_congr rfl
  intro i _
  rw [← Equiv.sum_comp s.perm, Finset.mul_sum,Finset.mul_sum]
  exact sum_congr rfl fun j _ => by rw [entry,pull,pull]; ring

theorem projection {P : Sq ι} (h : Projection P) : Projection (s.push P) where
  symm := by rw [IsSymm,← push_transpose,h.symm.eq]
  idem := by rw [← map_mul,h.idem]

end Signed
end Plaquette
