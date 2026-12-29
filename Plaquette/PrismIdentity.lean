module

public import Plaquette.PrismAccuracy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Exact double-resolvent splitting on the full two-body matrix space.
No tail of the spectrum is discarded. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seven
open Tensor Matrix
namespace Prism

namespace Clean
variable {K : Op Orb} (p : Clean K) {a : ℝ} (ha : 0 < a)
include p

theorem levels (i : Fock Orb) : 0 ≤ level p.symm i := by
  have g := p.psd (mode p.symm i)
  rwa [mode_eigen,dotProduct_smul,smul_eq_mul,mode_norm,mul_one] at g

include ha

theorem R_mode (i : Fock Orb) :
    R p ha *ᵥ mode p.symm i = (level p.symm i + a)⁻¹ • mode p.symm i := by
  have h := congrArg (fun M => M *ᵥ mode p.symm i) (left p ha)
  change (R p ha * raise K a) *ᵥ mode p.symm i = (1:Op Orb) *ᵥ mode p.symm i at h
  rw [← mulVec_mulVec,raise,add_mulVec,smul_mulVec,one_mulVec,
    mode_eigen,← add_smul,mulVec_smul] at h
  exact (eq_inv_smul_iff₀ (add_pos_of_nonneg_of_pos (p.levels i) ha).ne').mpr h

theorem T_mode (i : Fock Orb) :
    transform p ha *ᵥ mode p.symm i =
    (1-2*a*(level p.symm i + a)⁻¹) • mode p.symm i := by
  rw [transform_eq,R_mode,smul_smul,sub_smul,one_smul]

theorem carry {X : Op Orb} {c : ℝ} (x : Above p.symm X c) :
    Above p.symm (act (transform p ha) (transform p ha) X) c := by
  intro i j l
  rw [fourier_apply,← show (transform p ha)ᵀ = transform p ha from (T_symm p ha).eq,
    ← act_adj,act_rank,T_mode,T_mode,smul_vecMulVec,vecMulVec_smul,br_smul,br_smul,
    ← fourier_apply p.symm,x i j l,mul_zero,mul_zero]

theorem algebra (X : Op Orb) :
    X = (2*a) • joint K (act (R p ha) (R p ha) X) +
      act (transform p ha) (transform p ha) X := by
  let D := R p ha
  have s : Dᵀ = D := (R_symm p ha).eq
  have u : K * D = 1 - a • D := K_R p ha
  have v : D * K = 1 - a • D := R_K p ha
  change X = (2*a) • joint K (act D D X) + act (1-(2*a) • D) (1-(2*a) • D) X
  simp only [joint,act,transpose_sub,transpose_one,transpose_smul,s,p.symm.eq]
  rw [← Matrix.mul_assoc K,← Matrix.mul_assoc K, u,Matrix.mul_assoc (D*X),v]
  simp only [mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul,one_mul,mul_one]
  module

variable {X Y : Op Orb} {c : ℝ}

theorem one_step (x : Above p.symm X c) (h : 0 < c) (Y : Op Orb) :
    resol p.symm X Y = 2*a * br X (act (R p ha) (R p ha) Y) +
      resol p.symm X (act (transform p ha) (transform p ha) Y) := by
  conv_lhs => rw [algebra p ha Y]
  rw [add_resol,smul_resol,resol_swap _ X (joint _ _),resol,joint_adj p.symm,
    x.solve h,br_comm]

theorem split_two (x : Above p.symm X c) (y : Above p.symm Y c) (h : 0 < c) :
    resol p.symm X Y =
      2*a * (br X (act (R p ha) (R p ha) Y) +
        br (act (transform p ha) (transform p ha) X) (act (R p ha) (R p ha) Y)) +
      resol p.symm (act (transform p ha) (transform p ha) X)
        (act (transform p ha) (transform p ha) Y) := by
  let D := R p ha
  let T := transform p ha
  have g : T * D = D * T := by
    dsimp only [T,transform,D]
    rw [sub_mul,mul_sub,one_mul,mul_one,Matrix.smul_mul,Matrix.mul_smul]
  have e : br (act T T Y) (act D D X) = br (act T T X) (act D D Y) := by
    have d : Dᵀ = D := (R_symm p ha).eq
    have t : Tᵀ = T := (T_symm p ha).eq
    rw [br_comm,act_adj,d,act_comp,act_adj,t,act_comp,g]
  rw [one_step p ha x h,resol_swap _ X (act _ _ Y),
    one_step p ha (carry p ha y) h,resol_swap _ _ (act _ _ X),mul_add,add_assoc]
  change _ + (2*a * br (act T T Y) (act D D X) + _) = _
  rw [e]

end Clean

end Prism

end Seven
end Plaquette
