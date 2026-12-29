module

public import Plaquette.CedarSimple
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A sum of squares at first order in a signed boundary flux. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
open Matrix Tensor
open scoped Kronecker
namespace Willow
open Cedar
set_option synthInstance.maxSize 4096

variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι]
    {A C D X : Sq κ} {T : ι → Sq κ} {r w : ι → ℝ} {e : ℝ}

def changeAt (T : ι → Sq κ) (r w : ι → ℝ) (Y : Sq κ) :=
  ∑ i, r i • (w i • (T i*Y*(T i)ᵀ))

def mismatch (X B : Sq κ) (u : ℝ) := B*X-X*B + u • B

omit [DecidableEq κ] in
theorem swap (T : ι → Sq κ) (r w : ι → ℝ) (Y : Sq κ) :
    (changeAt T r w Y)ᵀ = changeAt T r w Yᵀ := by
  simp only [changeAt,transpose_sum,transpose_smul,transpose_mul,transpose_transpose,mul_assoc]

omit [DecidableEq κ] in
theorem expand (B X C : Sq κ) (u : ℝ) :
    mismatch X B u * C * (mismatch X B u)ᵀ =
      (B*X-X*B)*C*(B*X-X*B)ᵀ - (u • (B*C*Bᵀ))*Xᵀ - X*(u • (B*C*Bᵀ))
      + u • (B*(X*C)*Bᵀ) + u • (B*(C*Xᵀ)*Bᵀ) + (u*u) • (B*C*Bᵀ) := by
  simp only [mismatch,transpose_add,transpose_sub,transpose_smul,transpose_mul,add_mul,mul_add,
    sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,smul_add,smul_sub,mul_assoc,smul_smul]
  abel

omit [DecidableEq κ] in
theorem square (A X C : Sq κ) (T : ι → Sq κ) (r w : ι → ℝ) :
    (∑ i, r i • (mismatch X (T i) (w i)*C*(mismatch X (T i) (w i))ᵀ)) =
      action A T r (X*C*Xᵀ) - (action A T r (X*C) + changeAt T r w C)*Xᵀ -
      X*(action A T r (C*Xᵀ) + changeAt T r w C) + X*action A T r C*Xᵀ +
      changeAt T r w (X*C) + changeAt T r w (C*Xᵀ) + changeAt T r (w*w) C := by
  simp only [expand,changeAt,smul_add,smul_sub,sum_add_distrib,sum_sub_distrib,Pi.mul_apply,
    add_mul,mul_add,Matrix.sum_mul,Matrix.mul_sum,mul_smul_comm,smul_mul_assoc,← Cedar.square A]
  abel

end Willow
end Plaquette
