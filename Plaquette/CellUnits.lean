module

public import Plaquette.CellCorner
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A corner from matrix units. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Cellar
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology
open scoped Matrix.Norms.L2Operator
variable {ι κ α : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

structure Units (ι κ : Type) [Fintype κ] [DecidableEq ι] where
  e : ι → ι → Sq κ
  mul : ∀ i j k l, e i j * e k l = if j=k then e i l else 0
  tr : ∀ i j, (e i j)ᵀ = e j i

namespace Units
variable (F : Units ι κ)
def extend : Sq ι →ₗ[ℝ] Sq κ where
  toFun X := ∑ i, ∑ j, X i j • F.e i j
  map_add' := by intros;simp only [Matrix.add_apply,add_smul,sum_add_distrib]
  map_smul' := by
    intros;simp only [Matrix.smul_apply,smul_eq_mul,mul_smul,smul_sum,RingHom.id_apply]

omit [DecidableEq κ] in
theorem formula (X : Sq ι) : F.extend X = ∑ i, ∑ j, X i j • F.e i j := rfl

omit [DecidableEq κ] in
theorem single (i j : ι) (x : ℝ) :
    F.extend (Matrix.single i j x) = x • F.e i j := by
  simp [formula,single_apply,ite_and,ite_smul]

omit [DecidableEq κ] in
theorem products (A B : Sq ι) : F.extend (A*B) = F.extend A * F.extend B := by
  rw [matrix_eq_sum_single A,matrix_eq_sum_single B]
  simp only [map_sum,Finset.mul_sum,Finset.sum_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  rw [F.single,F.single,Matrix.smul_mul,Matrix.mul_smul,smul_smul,F.mul]
  by_cases h : l=i
  · subst i;rw [single_mul_single_same,F.single,ite_eq_left rfl]
  rw [single_mul_single_of_ne _ _ _ _ h,map_zero,ite_eq_right h,smul_zero]

omit [DecidableEq κ] in
theorem trans (A : Sq ι) : F.extend Aᵀ = (F.extend A)ᵀ := by
  simp only [formula,transpose_sum,transpose_smul,F.tr,transpose_apply]
  rw [sum_comm]

def corner : Corner ι κ := ⟨F.extend,F.products,F.trans⟩

theorem P_eq : F.corner.P = ∑ i, F.e i i := by
  change F.extend 1 = _
  rw [← sum_single_one,map_sum]
  simp only [F.single,one_smul]

omit [DecidableEq κ] in
theorem extract (A : Sq ι) (x y : ι) :
    F.e x x * F.extend A * F.e y y = A x y • F.e x y := by
  simp only [formula,Finset.mul_sum,Finset.sum_mul,Matrix.mul_smul,Matrix.smul_mul,F.mul,
    ite_mul,zero_mul,smul_ite,smul_zero]
  rw [sum_eq_single x]
  · simp
  · intro i _ hi
    simp [Ne.symm hi]
  simp

end Units

end Cellar
end Plaquette
