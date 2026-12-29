module

public import Plaquette.ThetaForm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-! One symmetric pivot and its lower block. No assumptions on the order or indexing of the remaining coordinates. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Jacobi
open Tensor

variable {I : Type} [Fintype I] {A B : Sq (Option I)}
def join {α : Type} (t : α) (x : I → α) : Option I → α
  | none => t
  | some i => x i

def rear {α : Type} (v : Option I → α) : I → α := fun i => v (some i)

def center (A : Sq (Option I)) := A none none
def off (A : Sq (Option I)) : V I := fun i => A none (some i) / center A
def block (A : Sq (Option I)) : Sq I := A.submatrix some some
def schur (A : Sq (Option I)) : Sq I :=
  block A - center A • vecMulVec (off A) (off A)

omit [Fintype I] in
theorem append {α : Type} (v : Option I → α) : join (v none) (rear v) = v := by
  funext i; cases i <;> rfl

theorem dot_join (x y : V (Option I)) :
    x ⬝ᵥ y = x none * y none + rear x ⬝ᵥ rear y :=
  Fintype.sum_option _

theorem head_pos (ha : Nice A) : 0 < center A := by
  classical
  have h := ha.2 (Pi.single none 1) (by intro h; simpa using congrFun h none)
  simpa [q,dotProduct,Pi.single_apply,mulVec,center] using h

theorem head_eq (ha : Nice A) (x : V (Option I)) :
    (A *ᵥ x) none = center A * (x none + off A ⬝ᵥ rear x) := by
  change A none ⬝ᵥ x = _
  rw [dot_join,mul_add]
  congr 1
  rw [dotProduct,dotProduct,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_assoc,off,mul_div_cancel₀ _ (head_pos ha).ne']
  rfl

theorem tail_eq (ha : Nice A) (x : V (Option I)) :
    rear (A *ᵥ x) = schur A *ᵥ rear x + (A *ᵥ x) none • off A := by
  rw [schur,sub_mulVec,smul_mulVec,vecMulVec_mulVec,head_eq ha]
  funext i
  change A (some i) ⬝ᵥ x = _
  have hu : A (some i) none = A none (some i) := congrFun (congrFun ha.1.eq none) (some i)
  have hh : (block A *ᵥ rear x) i = rear (A (some i)) ⬝ᵥ rear x := rfl
  rw [dot_join,hu,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,
    Pi.smul_apply,smul_eq_mul,smul_eq_mul,hh]
  change _ = _ - center A * ((A none (some i)/center A) * (off A ⬝ᵥ rear x)) + _ * (A none (some i)/center A)
  have hc := head_pos ha
  field_simp
  ring

theorem q_pivot (ha : Nice A) (x : V (Option I)) :
    q A x = center A * (x none + off A ⬝ᵥ rear x)^2 + q (schur A) (rear x) := by
  rw [q,dot_join,tail_eq ha,head_eq ha,dotProduct_add,dotProduct_smul,
    smul_eq_mul,dotProduct_comm _ (off A),q]
  ring

theorem schur_nice (ha : Nice A) : Nice (schur A) := by
  constructor
  · have h : (block A).IsSymm := ha.1.submatrix _
    simp [Matrix.IsSymm,schur,transpose_vecMulVec,h.eq]
  intro x hx
  let w := join (-(off A ⬝ᵥ x)) x
  have hh := ha.2 w (by
    intro he
    exact hx (congrArg rear he))
  rw [q_pivot ha] at hh
  change 0 < center A * (-(off A ⬝ᵥ x) + off A ⬝ᵥ x)^2 + q (schur A) x at hh
  simpa using hh

end Jacobi
end Plaquette
