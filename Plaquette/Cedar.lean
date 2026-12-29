module

public import Plaquette.Forms
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Vec

/-! Reflected electronic Hamiltonians acting on real matrices. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
open Matrix Tensor
open scoped Kronecker
namespace Cedar

variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι]
  {A C D : Sq κ} {T : ι → Sq κ} {r : ι → ℝ} {e : ℝ}

def action (A : Sq κ) (T : ι → Sq κ) (r : ι → ℝ) (X : Sq κ) :=
  joint A X + ∑ i, r i • (T i * X * (T i)ᵀ)

def lift (A : Sq κ) (T : ι → Sq κ) (r : ι → ℝ) : Sq (κ × κ) :=
  A ⊗ₖ 1 + 1 ⊗ₖ A + ∑ i, r i • (T i ⊗ₖ T i)

def Generates (A : Sq κ) (T : ι → Sq κ) :=
  ∀ S : Subalgebra ℝ (Sq κ), A ∈ S → (∀ i, T i ∈ S) → ∀ X, X ∈ S

omit [DecidableEq κ] in
theorem combine (A : Sq κ) (T : ι → Sq κ) (r : ι → ℝ) (X Y : Sq κ) (s : ℝ) :
    action A T r (X + s • Y) = action A T r X + s • action A T r Y := by
  simp only [action,joint_add,joint_smul,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,
    smul_add,Finset.smul_sum,sum_add_distrib,smul_comm s]
  rw [add_add_add_comm]

omit [DecidableEq κ] in
theorem homogeneous (A : Sq κ) (T : ι → Sq κ) (r : ι → ℝ) (X : Sq κ) (s : ℝ) :
    action A T r (s • X) = s • action A T r X := by
  simp only [action,joint_smul,mul_smul_comm,smul_mul_assoc,smul_add,Finset.smul_sum,
    smul_comm s]

omit [DecidableEq κ] in
theorem symm (A : Sq κ) (T : ι → Sq κ) (r : ι → ℝ) (h : C.IsSymm) :
    (action A T r C).IsSymm := by
  simp only [IsSymm,action,transpose_add,← joint_swap,transpose_sum,transpose_smul,
    transpose_mul,transpose_transpose,h.eq,mul_assoc]

theorem unfold_vec (A : Sq κ) (T : ι → Sq κ) (r : ι → ℝ) (X : Sq κ) :
    lift A T r *ᵥ X.vec = (action A T r X).vec := by
  simp only [lift,action,joint,add_mulVec,sum_mulVec,smul_mulVec,kronecker_mulVec_vec,
    transpose_one,one_mul,mul_one,vec_add,vec_sum,vec_smul]
  rw [add_comm (X*Aᵀ).vec]

theorem adjoint (hs : (lift A T r).IsSymm) (X Y : Sq κ) :
    br X (action A T r Y) = br (action A T r X) Y := by
  rw [br,br,← vec_dotProduct_vec,← vec_dotProduct_vec,← unfold_vec,← unfold_vec,
    dotProduct_mulVec,← mulVec_transpose,hs.eq]

omit [DecidableEq κ] in
theorem br_positive (hn : C ≠ 0) : 0 < br C C := by
  refine lt_of_le_of_ne (br_nonneg _) ?_
  rw [ne_eq,eq_comm,br,← conjTranspose_eq_transpose_of_trivial,
    trace_conjTranspose_mul_self_eq_zero_iff]
  exact hn

omit [DecidableEq κ] in
theorem q_nonneg (hc : C.PosSemidef) (v : κ → ℝ) : 0 ≤ v ⬝ᵥ C *ᵥ v := by
  simpa only [star_trivial] using hc.dotProduct_mulVec_nonneg v

omit [DecidableEq κ] in
theorem q_zero (hc : C.PosSemidef) (v : κ → ℝ) : v ⬝ᵥ C *ᵥ v = 0 ↔ C *ᵥ v = 0 := by
  simpa only [star_trivial] using (hc.dotProduct_mulVec_zero_iff (x := v))

end Cedar
end Plaquette
