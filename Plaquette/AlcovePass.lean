module

public import Plaquette.AlcoveState
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing

/-! Passivity for an operator that may leave the given charge sector. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

open Matrix Tensor NormedSpace
namespace Alcove
variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
    {K P Q H D W R A B : Sq ι} {r β δ t : ℝ}

variable [Nonempty ι] (h : State K P)
include h

theorem passive (hq : Projection Q) (he : A*P=Q*A)
    (ha : ∀ x : ι → ℝ, x ⬝ᵥ ((A*Aᵀ) *ᵥ x) ≤ x ⬝ᵥ x)
    (hm : mass K Q ≤ r * mass K P) (t : ℝ) :
    mean K P (Aᵀ * (K * A - A * K - t • A)) ≤ Real.exp (-t) * r := by
  have hw : (A*P)*(A*P)ᵀ = Q*(A*Aᵀ)*Q := by rw [he,transpose_mul,hq.symm.eq];simp only [mul_assoc]
  have hd : (exp K * (Q * (A*Aᵀ) * Q)).trace ≤ mass K Q := by
    apply (div_le_div_iff_of_pos_right (exp_trace_pos h.symm)).mp
    refine Gibbs.mono h.symm (A:=Q*(A*Aᵀ)*Q) (B:=Q) (fun x => ?_)
    rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec x Q,← mulVec_transpose,hq.symm.eq]
    exact (ha _).trans_eq (by rw [← gram_quad,hq.square])
  have hx : K*(A*P)-A*P*K-t • (A*P) = (K*A-A*K-t • A)*P := by
    rw [sub_mul,sub_mul,Matrix.smul_mul,mul_assoc K A,mul_assoc A P,h.still.eq,mul_assoc A K]
  have ht := gibbs_inequality h.symm (A*P) t
  rw [hw,hx,transpose_mul,h.proj.symm.eq,← mul_assoc _ _ P, mul_assoc P Aᵀ] at ht
  rw [formula h,div_le_iff₀ h.pos,mul_assoc (Real.exp _)]
  exact ht.trans (mul_le_mul_of_nonneg_left (hd.trans hm) (Real.exp_pos _).le)

end Alcove
end Plaquette
