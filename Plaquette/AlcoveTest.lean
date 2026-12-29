module

public import Plaquette.AlcoveForms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing

/-! Sandwich estimates in a prescribed sector. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

open Matrix Tensor NormedSpace
namespace Alcove
variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
    {K P Q H D W R A B : Sq ι} {r β δ t : ℝ}

variable [Nonempty ι]

theorem root_bound (hK : State K P) (hR : Projection R) :
    0 ≤ mean K P R ∧ mean K P R ≤ Real.sqrt (mean K P R) ∧ Real.sqrt (mean K P R) ≤ 1 := by
  have hp := positive hK hR.nonneg
  have hm : mean K P R ≤ 1 := le_scalar hK fun x => by rw [one_mul]; exact hR.le x
  have hr := Real.sqrt_le_sqrt hm
  rw [Real.sqrt_one] at hr
  exact ⟨hp,by nlinarith [Real.sq_sqrt hp,Real.sqrt_nonneg (mean K P R)],hr⟩

theorem proj_cross (hK : State K P) (hR : Projection R) (hw : Bound W r) (hr : 0 ≤ r) :
    |mean K P (R * W)| ≤ r * Real.sqrt (mean K P R) := by
  have hc := cross hK hw hr R 1
  rw [hR.square,transpose_one,one_mul,mean_one hK,Real.sqrt_one,
    mul_one,mul_one,hR.symm.eq] at hc
  exact hc

theorem active_bound (hK : State K P) (hR : Projection R) (hw : Bound W r)
    (hr : 0 ≤ r) (hz : (1 - R) * W * (1 - R) = 0) :
    |mean K P W| ≤ 2*r*Real.sqrt (mean K P R) := by
  have he : W = R * W + (1 - R) * W * R := by
    rw [mul_sub,mul_one,sub_mul,one_mul] at hz
    rw [sub_mul,one_mul,← sub_eq_zero.mp hz]
    abel
  have h₁ := proj_cross hK hR hw hr
  have h₂ := cross hK hw hr (1-R) R
  rw [hR.compl.square,hR.square,hR.compl.symm.eq] at h₂
  have h₃ := (root_bound hK hR.compl).2.2
  rw [he,map_add]
  refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_left h₃ (mul_nonneg hr (Real.sqrt_nonneg (mean K P R)))]


end Alcove
end Plaquette
