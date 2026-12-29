module

public import Plaquette.OpSize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Real matrices for the doublet spin. The y component is multiplied
by i. No extra spin degrees of freedom are introduced. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


def rx := (1/2:ℝ) • (unit true false + unit false true)
def ry := (1/2:ℝ) • (unit true false - unit false true)
def rz := (1/2:ℝ) • (unit true true - unit false false)

theorem rx_tr : rxᵀ = rx := by rw [rx,transpose_smul,transpose_add,unit_tr,unit_tr,add_comm]
theorem ry_tr : ryᵀ = -ry := by rw [ry,transpose_smul,transpose_sub,unit_tr,unit_tr,← neg_sub,smul_neg]
theorem rz_tr : rzᵀ = rz := by rw [rz,transpose_smul,transpose_sub,unit_tr,unit_tr]

theorem rx_even : Commute parity rx :=
  ((unit_even _ _).add_right (unit_even _ _)).smul_right _
theorem ry_even : Commute parity ry :=
  ((unit_even _ _).sub_right (unit_even _ _)).smul_right _
theorem rz_even : Commute parity rz :=
  ((unit_even _ _).sub_right (unit_even _ _)).smul_right _

theorem rx_l : sieve * rx = rx := by rw [rx,Matrix.mul_smul,mul_add,unit_l,unit_l]
theorem ry_l : sieve * ry = ry := by rw [ry,Matrix.mul_smul,mul_sub,unit_l,unit_l]
theorem rz_l : sieve * rz = rz := by rw [rz,Matrix.mul_smul,mul_sub,unit_l,unit_l]
theorem rx_r : rx * sieve = rx := by rw [rx,Matrix.smul_mul,add_mul,unit_r,unit_r]
theorem ry_r : ry * sieve = ry := by rw [ry,Matrix.smul_mul,sub_mul,unit_r,unit_r]
theorem rz_r : rz * sieve = rz := by rw [rz,Matrix.smul_mul,sub_mul,unit_r,unit_r]

theorem both_atoms : sieve = unit true true + unit false false := by
  rw [sieve_eq,Fintype.sum_bool]

theorem rx_sq : rx * rx = (1/4:ℝ) • sieve := by
  simp only [rx,both_atoms,Matrix.smul_mul,Matrix.mul_smul,mul_add,add_mul,
    unit_mul,Bool.false_eq_true,reduceCtorEq,ite_true,ite_false,add_zero,zero_add]
  module

theorem ry_sq : ry * ry = (-1/4:ℝ) • sieve := by
  simp only [ry,both_atoms,Matrix.smul_mul,Matrix.mul_smul,mul_sub,sub_mul,
    unit_mul,Bool.false_eq_true,reduceCtorEq,ite_true,ite_false,sub_zero,zero_sub]
  module

theorem rz_sq : rz * rz = (1/4:ℝ) • sieve := by
  simp only [rz,both_atoms,Matrix.smul_mul,Matrix.mul_smul,mul_sub,sub_mul,
    unit_mul,Bool.false_eq_true,reduceCtorEq,ite_true,ite_false,sub_zero,zero_sub]
  module

theorem rx_ry : rx * ry = (-1/2:ℝ) • rz := by
  simp only [rx,ry,rz,Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_sub,add_mul,
    unit_mul,Bool.false_eq_true,reduceCtorEq,ite_true,ite_false,add_zero,zero_add]
  module

theorem rx_rz : rx * rz = (-1/2:ℝ) • ry := by
  simp only [rx,ry,rz,Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_sub,add_mul,
    unit_mul,Bool.false_eq_true,reduceCtorEq,ite_true,ite_false,add_zero,zero_add]
  module

theorem ry_rx : ry * rx = (1/2:ℝ) • rz := by
  have he := congrArg Matrix.transpose rx_ry
  rw [transpose_mul,ry_tr,rx_tr,transpose_smul,rz_tr,neg_mul,neg_eq_iff_eq_neg] at he
  rw [he,← neg_smul,neg_div,neg_neg]

theorem rz_rx : rz * rx = (1/2:ℝ) • ry := by
  have he := congrArg Matrix.transpose rx_rz
  rw [transpose_mul,rz_tr,rx_tr,transpose_smul,ry_tr,smul_neg] at he
  rw [he,← neg_smul,neg_div,neg_neg]

theorem sieve_p : sieve * parity = sieve := even_low _


variable {κ : Type} [Fintype κ] [DecidableEq κ]

namespace Rep

variable (E : Rep κ)

def x (p : Bool) := polarity p • E.atSite rx
def y := E.atSite ry
def z := E.atSite rz

theorem x_tr (p : Bool) : (E.x p)ᵀ = E.x p := by rw [x,transpose_smul,← E.tr,rx_tr]
theorem y_tr : E.yᵀ = -E.y := by rw [y,← E.tr,ry_tr,map_neg]
theorem z_tr : E.zᵀ = E.z := by rw [z,← E.tr,rz_tr]
theorem x_x (p : Bool) : E.x p * E.x p = (1/4:ℝ) • E.P := by
  have hp : polarity p * polarity p = 1 := by cases p <;> norm_num [polarity]
  rw [x,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hp,one_smul,← map_mul,rx_sq,map_smul]
theorem z_z : E.z * E.z = (1/4:ℝ) • E.P := by rw [z,← map_mul,rz_sq,map_smul]
theorem y_y : E.y * E.y = (-1/4:ℝ) • E.P := by rw [y,← map_mul,ry_sq,map_smul]

theorem x_norm (p : Bool) : ‖E.x p‖ ≤ 1/2 := by
  have ht := gram_norm (E.x p)
  rw [E.x_tr,E.x_x,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4)] at ht
  nlinarith [short E.P_proj]

theorem z_norm : ‖E.z‖ ≤ 1/2 := by
  have ht := gram_norm E.z
  rw [E.z_tr,E.z_z,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4)] at ht
  nlinarith [short E.P_proj]

end Rep

end Lattice
end Plaquette
