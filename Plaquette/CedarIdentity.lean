module

public import Plaquette.Cedar
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! An exact sum of commutator squares for the reflected action. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
open Matrix Tensor
open scoped Kronecker
namespace Cedar

variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι]
  {A C D : Sq κ} {T : ι → Sq κ} {r : ι → ℝ} {e : ℝ}

omit [DecidableEq κ] in
theorem square (A C X : Sq κ) (T : ι → Sq κ) (r : ι → ℝ) :
    action A T r (X*C*Xᵀ) - action A T r (X*C)*Xᵀ - X*action A T r (C*Xᵀ)
      + X*action A T r C*Xᵀ =
      ∑ i, r i • ((T i*X-X*T i)*C*(T i*X-X*T i)ᵀ) := by
  have h (B : Sq κ) :
      (B*X-X*B)*C*(B*X-X*B)ᵀ =
      B*(X*C*Xᵀ)*Bᵀ - B*(X*C)*Bᵀ*Xᵀ - X*(B*(C*Xᵀ)*Bᵀ) + X*(B*C*Bᵀ)*Xᵀ := by
    simp only [transpose_sub,transpose_mul,sub_mul,mul_sub,mul_assoc]
    abel
  simp only [h,action,joint,add_mul,mul_add,Matrix.sum_mul,Matrix.mul_sum,smul_mul_assoc,
    mul_smul_comm,smul_add,smul_sub,sum_add_distrib,sum_sub_distrib,mul_assoc]
  abel

omit [DecidableEq κ] in
theorem transpose_action (A : Sq κ) (T : ι → Sq κ) (r : ι → ℝ) (Y : Sq κ) :
    (action A T r Y)ᵀ = action A T r Yᵀ := by
  simp only [action,transpose_add,← joint_swap,transpose_sum,transpose_smul,transpose_mul,
    transpose_transpose,mul_assoc]

theorem dissipation (hs : (lift A T r).IsSymm) (hc : C.PosDef)
    (he : action A T r C = e • C) {X : Sq κ} {u : ℝ}
    (hu : action A T r (X*C) = u • (X*C)) :
    2 * (e-u) * br C (X*C*Xᵀ) =
      ∑ i, r i * br C ((T i*X-X*T i)*C*(T i*X-X*T i)ᵀ) := by
  have hv := congrArg Matrix.transpose hu
  rw [transpose_action,transpose_smul,transpose_mul,hc.isHermitian.isSymm.eq] at hv
  have hz := congrArg (br C) (square A C X T r)
  simp only [hu,hv,he,add_br,sub_br,smul_mul_assoc,mul_smul_comm,← mul_assoc,
    smul_br,sum_br,adjoint hs C,br_smul] at hz
  rw [← hz]
  ring

end Cedar
end Plaquette
