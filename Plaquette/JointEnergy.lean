module

public import Plaquette.Duet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Normalization and the number contribution to the second moment. -/

@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Local
open Tensor

def srcSS (l : Levels) := source (sUnit l) (sUnit l)
def srcBB (l : Levels) := source (bUnit l) (bUnit l)
def srcSB (l : Levels) := source (sUnit l) (bUnit l)
def symSrc (l : Levels) := srcSB l - (srcSB l)ᵀ
def antiSrc (l : Levels) := srcSB l + (srcSB l)ᵀ

theorem joint_coeff (A B X : Two) (a : ℝ) :
    joint (A + a • B) X = joint A X + a • joint B X := by
  simp only [joint,transpose_add,transpose_smul,Matrix.add_mul,Matrix.mul_add,
    Matrix.smul_mul,Matrix.mul_smul,smul_add]
  abel

theorem joint_sub_coeff (A B X : Two) (a : ℝ) :
    joint (A - a • B) X = joint A X - a • joint B X := by
  rw [sub_eq_add_neg,← neg_smul,joint_coeff,neg_smul,sub_eq_add_neg]

theorem joint_bare (U d : ℝ) (X : Two) :
    br X (joint (bare U d) X) = br X (joint unitEdges.mat X) +
      d * br X (joint diagEdges.mat X) + U * br X (joint doubles.mat X) := by
  rw [bare,joint_coeff,joint_coeff,add_br,add_br,smul_br,smul_br]

theorem joint_bb (l : Levels) (U d : ℝ) :
    br (srcBB l) (joint (base l U d) (srcBB l)) =
    br (srcBB l) (joint (bare U d) (srcBB l)) + 2*l.Y * br (srcBB l) (srcBB l) := by
  have he : joint electrons.mat (srcBB l) = ((4:ℝ)+4) • srcBB l :=
    source_charge (b_charge l) (b_charge l)
  have h1 : joint 1 (srcBB l) = srcBB l + srcBB l := by rw [joint,one_mul,transpose_one,mul_one]
  rw [base,shifted,localH,joint_sub_coeff,joint_sub_coeff,h1,he,
    sub_br,sub_br,smul_br,smul_br,smul_br,add_br,mu,bottom]
  ring

theorem square_factor (s b : ℝ) (hs : 0 < s) (hb : 0 < b) :
    ((Real.sqrt (4*s))⁻¹*(Real.sqrt (4*b))⁻¹)^2 = 1 / (16*s*b) := by
  rw [mul_pow,inv_pow,inv_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  field_simp
  norm_num

theorem scalar_square (a : ℝ) (X : Two) :
    br (a • X) (a • X) = a^2 * br X X := by
  rw [br_smul,smul_br,sq,mul_assoc]

theorem scalar_joint (a : ℝ) (X A : Two) :
    br (a • X) (joint A (a • X)) = a^2 * br X (joint A X) := by
  rw [joint_smul,br_smul,smul_br,sq,mul_assoc]

end Local
end Plaquette
