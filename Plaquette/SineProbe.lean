module

public import Plaquette.Transit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! The two-face commutator identity for an arbitrary real twist. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Surface
open Tensor Mirror
open scoped Kronecker


namespace Phase
variable {I : Type} [Fintype I]


variable {r j x : I → ℝ} {S T : Sq I}

structure Bridge (r j x : I → ℝ) (T S : Sq I) : Prop where
  quiet : Quiet r x
  left : Carries r j 1 T
  right : Carries r j 0 S
  swap : Commute (T-S) (signed r S)

theorem Bridge.across (h : Bridge r j x T S) (α : ℝ) :
    (cs α j * (r * (Tᵀ *ᵥ x))) ⬝ᵥ (r * (S *ᵥ x)) = (cs α j*x) ⬝ᵥ ((T*S)ᵀ *ᵥ x) := by
  have hs : S *ᵥ (cs α j*x) = cs α j*(S *ᵥ x) :=
    h.right.pass (fun z => Real.cos (α*z)) x
  rw [mul_left_comm (cs α j),mul_dot,h.right.unit h.quiet,mul_dot,← hs,
    dotProduct_comm (cs α j*x),transpose_mul,← mulVec_mulVec,transpose_dot S]

theorem Bridge.translate (h : Bridge r j x T S) (α : ℝ) :
    (T-S)ᵀ *ᵥ (sn α j*x) = sn α j*((T-S)ᵀ *ᵥ x) +
      (Real.cos α-1) • (sn α j * (Tᵀ *ᵥ x)) -
      Real.sin α • (cs α j * (r * (Tᵀ *ᵥ x))) := by
  have hs : Sᵀ *ᵥ (sn α j*x) = sn α j*(Sᵀ *ᵥ x) :=
    h.right.tr.pass (fun z => Real.sin (α*z)) x
  rw [transpose_sub,sub_mulVec,sub_mulVec,h.left.tr.shift h.quiet,hs,mul_sub,sub_smul,one_smul]
  abel

theorem Bridge.sine (h : Bridge r j x T S) (α : ℝ) :
    Real.sin α * ((cs α j*x) ⬝ᵥ ((T*S)ᵀ *ᵥ x)) =
      (sn α j*((T-S)ᵀ *ᵥ x)) ⬝ᵥ (r * (S *ᵥ x)) +
      (Real.cos α-1)*((sn α j*(Tᵀ *ᵥ x)) ⬝ᵥ (r * (S *ᵥ x))) +
      (sn α j*(r * (Sᵀ *ᵥ x))) ⬝ᵥ ((T-S) *ᵥ x) := by
  have hb : ((T-S)ᵀ *ᵥ (sn α j*x)) ⬝ᵥ (signed r S *ᵥ x) =
      ((signed r S)ᵀ *ᵥ (sn α j*x)) ⬝ᵥ ((T-S) *ᵥ x) := by
    rw [transpose_dot,transpose_dot,mulVec_mulVec,h.swap.eq,mulVec_mulVec]
  have hs : Sᵀ *ᵥ (sn α j*x) = sn α j*(Sᵀ *ᵥ x) :=
    h.right.tr.pass (fun z => Real.sin (α*z)) x
  rw [h.translate,h.quiet.sign,(h.quiet.by_mul _).adjoint,hs,mul_left_comm r (sn α j),
    sub_dotProduct,add_dotProduct,smul_dotProduct,smul_dotProduct,h.across,neg_dotProduct,
    smul_eq_mul,smul_eq_mul] at hb
  linarith only [hb]

end Phase

end Surface
end Plaquette
