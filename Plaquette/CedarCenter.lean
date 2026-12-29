module

public import Plaquette.Cedar
import Mathlib.Tactic.Abel

/-! The commutant of all boundary and interior generators. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
open Matrix Tensor
open scoped Kronecker
namespace Cedar

variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι]
  {A C D : Sq κ} {T : ι → Sq κ} {r : ι → ℝ} {e : ℝ}

def commutant (X : Sq κ) : Subalgebra ℝ (Sq κ) where
  carrier := {Y | Y*X = X*Y}
  add_mem' := by
    intro Y Z hY hZ
    change (Y+Z)*X = X*(Y+Z)
    rw [add_mul,mul_add,hY,hZ]
  mul_mem' := by
    intro Y Z hY hZ
    change (Y*Z)*X = X*(Y*Z)
    rw [mul_assoc,hZ,← mul_assoc,hY,mul_assoc]
  algebraMap_mem' := by
    intro a
    exact Algebra.commutes a X

omit [Fintype ι] in
theorem scalar [Nonempty κ] (hg : Generates A T) {X : Sq κ}
    (ha : A * X = X * A) (ht : ∀ i, T i * X = X * T i) :
    ∃ z : ℝ, X = z • (1 : Sq κ) := by
  obtain ⟨a⟩ := (inferInstance : Nonempty κ)
  refine ⟨X a a,?_⟩
  ext j i
  have he : Matrix.single i a 1 * X = X * Matrix.single i a 1 := hg (commutant X) ha ht _
  have h := congrFun (congrFun he j) a
  rw [mul_single_apply_same,mul_one] at h
  rw [Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  by_cases e : j = i
  · subst j
    rw [single_mul_apply_same,one_mul] at h
    simp [← h]
  · rw [single_mul_apply_of_ne _ _ _ _ _ e] at h
    simp [e,← h]

omit [DecidableEq κ] in
theorem defect (A C X : Sq κ) (hr : ι → ℝ) (ht : ∀ i, T i * X = X * T i) :
    action A T hr (X*C) = X*action A T hr C + (A*X-X*A)*C := by
  have h (i : ι) : T i * (X*C) * (T i)ᵀ = X*(T i*C*(T i)ᵀ) := by
    rw [← mul_assoc,ht,mul_assoc,mul_assoc,mul_assoc]
  simp only [action,h,joint,mul_add,Matrix.mul_sum,mul_smul_comm,sub_mul,mul_assoc]
  abel

end Cedar
end Plaquette
