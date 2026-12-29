module

public import Plaquette.WillowSquare
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! First-order perturbation theory written as a weighted cost on boundary channels. -/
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

def source (A : Sq κ) (T : ι → Sq κ) (r w : ι → ℝ) (C Y : Sq κ) (e : ℝ) : Prop :=
  action A T r Y + changeAt T r w C = e • Y

theorem cost (hs : (lift A T r).IsSymm) (hc : C.PosDef)
    (he : action A T r C = e • C) (hu : source A T r w C (X*C) e) :
    ∑ i, r i * br C (mismatch X (T i) (w i)*C*(mismatch X (T i) (w i))ᵀ) =
      2 * br C (changeAt T r w (X*C)) + br C (changeAt T r (w*w) C) := by
  unfold source at hu
  have hv := congrArg Matrix.transpose hu
  rw [transpose_add,transpose_action,swap,transpose_smul,transpose_mul,hc.isHermitian.isSymm.eq] at hv
  have hj : br C (changeAt T r w (C*Xᵀ)) = br C (changeAt T r w (X*C)) := by
    rw [← br_swap C (changeAt T r w (X*C)),swap,transpose_mul,hc.isHermitian.isSymm.eq]
  have hz := congrArg (br C) (Willow.square A X C T r w)
  rw [hu,hv,he] at hz
  simp only [add_br,sub_br,smul_mul_assoc,mul_smul_comm,← mul_assoc,
    smul_br,sum_br,adjoint hs C,br_smul,he,hj] at hz
  rw [hz]
  ring

omit [DecidableEq κ] in
theorem flat (h : ∀ i, mismatch X (T i) (w i) = 0) (A C : Sq κ) (r : ι → ℝ) :
    action A T r (X*C) + changeAt T r w C = X*action A T r C + (A*X-X*A)*C := by
  have hs (i : ι) : T i * (X*C) * (T i)ᵀ + w i • (T i * C * (T i)ᵀ) =
      X*(T i*C*(T i)ᵀ) := by
    have hx := h i
    rw [mismatch,sub_add_eq_add_sub,sub_eq_zero] at hx
    rw [← mul_assoc,← smul_mul_assoc,← smul_mul_assoc,← add_mul,← add_mul,hx]
    simp only [mul_assoc]
  rw [action,changeAt,add_assoc,← sum_add_distrib]
  simp only [← smul_add,hs]
  simp only [action,joint,mul_add,Matrix.mul_sum,mul_smul_comm,sub_mul,mul_assoc]
  abel

end Willow
end Plaquette
