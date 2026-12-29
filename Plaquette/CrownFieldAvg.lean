module

public import Plaquette.CrownTrial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The trial state has the exact required transverse and longitudinal one-site means. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crown
open Filter Topology
variable {t w v u x y r q n γ : ℝ}

open Matrix NormedSpace Tensor
open scoped Matrix.Norms.L2Operator
variable {κ : Type} [Fintype κ] [DecidableEq κ]
  {A C R S Z P Q X Y : Sq κ} {f : Sq κ →ₗ[ℝ] ℝ}

variable {J : Type} [Fintype J] [DecidableEq J] {i j : J}

theorem side_trace (r γ w : ℝ) : (side r γ w).trace = 1 := by
  norm_num [trace,Fintype.sum_bool,side,field,flat,up,down,axial,single_apply,poleBit]
  ring

theorem side_high (r γ w : ℝ) : (side r γ w * up).trace = (w⁻¹*r)/2 := by
  norm_num [trace,Fintype.sum_bool,side,field,flat,up,down,axial,single_apply,poleBit,Matrix.mul_apply]
  ring

theorem side_low (r γ w : ℝ) : (side r γ w * down).trace = (w⁻¹*r)/2 := by
  norm_num [trace,Fintype.sum_bool,side,field,flat,up,down,axial,single_apply,poleBit,Matrix.mul_apply]
  ring

theorem side_axial (r γ w : ℝ) : (side r γ w * axial).trace = (w⁻¹*γ)/2 := by
  norm_num [trace,Fintype.sum_bool,side,field,flat,up,down,axial,single_apply,poleBit,Matrix.mul_apply]
  ring

theorem RingPoint.weight (h : RingPoint t w r γ) :
    (exp (singleField t r γ)).trace = mass (t*w) := by
  rw [h.two,trace_add,trace_smul,trace_smul,side_trace,side_trace,
    smul_eq_mul,smul_eq_mul,mul_one,mul_one,mass,add_comm]

theorem Saddle.split (h : Saddle t w) :
    Real.exp (t*w/2) - Real.exp (-(t*w)/2) = (2*w)*mass (t*w) := by
  have he : Real.exp (t*w/2) = Real.exp (-(t*w)/2) * Real.exp (t*w) := by
    rw [← Real.exp_add];congr 1;ring
  rw [mass,he]
  have hv := h.fixed
  rw [orient,sub_eq_iff_eq_add'] at hv
  have hh := sub_eq_of_eq_add hv
  rw [eq_div_iff (by positivity)] at hh
  linarith only [congrArg (Real.exp (-(t*w)/2) * ·) hh]

theorem RingPoint.thermal (h : RingPoint t w r γ) (A : Sq Bool) (x : ℝ)
    (hs : ∀ y, (side r γ y * A).trace = (y⁻¹*x)/2) :
    (exp (singleField t r γ) * A).trace = x * (exp (singleField t r γ)).trace := by
  have hw : 0 < w := by linarith [h.left]
  rw [h.weight,h.two,add_mul,Matrix.smul_mul,Matrix.smul_mul,trace_add,
    trace_smul,trace_smul,hs,hs,inv_neg,smul_eq_mul,smul_eq_mul]
  field_simp
  rw [← sub_eq_add_neg,← neg_div,h.toSaddle.split];ring

end Crown
end Plaquette
