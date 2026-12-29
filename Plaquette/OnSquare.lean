module

public import Plaquette.Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Recover the actual d-wave operator in the oriented site
representation, including the minus sign from two hole fields. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


def alignedD (p : Bool) := if p then -pairDᵀ else pairD

theorem sieve_pair : sieve * pairD * sieve = m0 center • unit true false := by
  apply ext_of_mulVec_single
  intro i
  rw [← mulVec_mulVec,← mulVec_mulVec,low_act,low_act,compressed_d,unit,smul_mulVec,
    vecMulVec_mulVec]
  ext j; simp [atom,state,mul_comm,mul_left_comm]

theorem sieve_aligned (p : Bool) :
    sieve * alignedD p * sieve = m0 center • (polarity p • rx + ry) := by
  have he := congrArg Matrix.transpose sieve_pair
  rw [transpose_mul,transpose_mul,(low_proj center).symm.eq,← Matrix.mul_assoc,transpose_smul,
    unit_tr] at he
  cases p
  · rw [alignedD,ite_eq_right Bool.false_ne_true,sieve_pair,rx,ry,polarity,
      ite_eq_right Bool.false_ne_true,one_smul]
    module
  · rw [alignedD,ite_eq_left rfl,mul_neg,neg_mul,he,rx,ry,polarity,ite_eq_left rfl]
    module


variable {κ : Type} [Fintype κ] [DecidableEq κ]

namespace Rep
variable (E : Rep κ)

def plusD (p : Bool) := E.atSite (alignedD p)

theorem plusD_low (p : Bool) : E.P * E.plusD p * E.P = m0 center • (E.x p + E.y) := by
  rw [P,plusD,← map_mul,← map_mul,sieve_aligned,map_smul,map_add,map_smul]
  rfl

theorem singlet_cap (i j : Fin 4) :
    ‖E.atSite (singlet Fin.val (slot i) (slot j))‖ ≤ 2 := by
  have hc (k : Orb) : ‖E.atSite (create Fin.val k)‖ ≤ 1 := short_creation E false k
  rw [singlet,map_add,map_mul,map_mul]
  exact (plus_cap (product_le (hc _) (hc _)) (product_le (hc _) (hc _))).trans (by norm_num)

theorem pairD_cap : ‖E.atSite pairD‖ ≤ 1 := by
  have hp (i : Fin 4) : ‖E.atSite (((-1:ℝ)^i.val) • singlet Fin.val (slot i) (slot (i+1)))‖ ≤ 2 := by
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    exact E.singlet_cap _ _
  rw [pairD,D,map_smul,map_sum,norm_smul]
  exact (mul_le_mul_of_nonneg_left (sum_norm hp) (norm_nonneg _)).trans (by norm_num)

theorem plusD_cap (p : Bool) : ‖E.plusD p‖ ≤ 1 := by
  unfold plusD alignedD
  split
  · rw [map_neg,E.tr,norm_neg,norm_tr]; exact E.pairD_cap
  · exact E.pairD_cap

end Rep

end Lattice
end Plaquette
