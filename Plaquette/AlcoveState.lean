module

public import Plaquette.Leak
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing

/-! Condition on a commuting projector. No positivity is required in neighboring sectors. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

open Matrix Tensor NormedSpace
namespace Alcove
variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
    {K P Q H D W R A B : Sq ι} {r β δ t : ℝ}

def mass (K P : Sq ι) := (exp K * P).trace

structure State (K P : Sq ι) : Prop where
  symm : K.IsSymm
  proj : Projection P
  still : Commute P K
  pos : 0 < mass K P

def mean (K P : Sq ι) : Sq ι →ₗ[ℝ] ℝ where
  toFun X := (exp K * (P * X)).trace / mass K P
  map_add' X Y := by rw [mul_add,mul_add,trace_add,add_div]
  map_smul' a X := by simp [trace_smul,mul_div_assoc]

theorem pad (hp : Projection P) (hc : Commute P K) (X : Sq ι) :
    (exp K * (P*X*P)).trace = (exp K * (P*X)).trace := by
  rw [← mul_assoc,trace_mul_comm _ P,← mul_assoc, hc.exp_right.eq,mul_assoc,
    ← mul_assoc P,hp.idem]

variable (h : State K P)
include h

theorem mean_one : mean K P 1 = 1 := by
  change (exp K * (P*1)).trace / _ = _
  rw [mul_one]
  exact div_self h.pos.ne'

theorem formula (X : Sq ι) :
    mean K P X = (exp K * (P*X*P)).trace / mass K P := by
  rw [pad h.proj h.still]
  rfl

variable [Nonempty ι]

theorem positive (ha : ∀ x : ι → ℝ, 0 ≤ x ⬝ᵥ (A *ᵥ x)) :
    0 ≤ mean K P A := by
  rw [formula h]
  apply div_nonneg _ h.pos.le
  have hb := Gibbs.positive (A:=P*A*P) h.symm (fun x => by
    rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec x P,← mulVec_transpose,h.proj.symm.eq]
    exact ha _)
  simpa using (le_div_iff₀ (exp_trace_pos h.symm)).mp hb

theorem mean_square (A : Sq ι) : 0 ≤ mean K P (Aᵀ*A) :=
  positive h fun x => by rw [gram_quad];exact quad_self _

theorem mean_sym (A : Sq ι) : mean K P Aᵀ = mean K P A := by
  rw [formula h,formula h]
  have he := Gibbs.avg_sym h.symm (P*A*P)
  rw [transpose_mul,transpose_mul,h.proj.symm.eq,← mul_assoc] at he
  exact congrArg (· / mass K P) ((div_left_inj₀ (exp_trace_pos h.symm).ne').mp he)

end Alcove
end Plaquette
