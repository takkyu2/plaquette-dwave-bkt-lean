module

public import Plaquette.CrownTally
public import Plaquette.Actual
public import Plaquette.Idle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Tilt a spin by a real transverse field. The trace and all one-site means will be computed exactly. -/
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

def field (r γ : ℝ) := r • flat + γ • axial
def singleField (t r γ : ℝ) := t • field r γ

structure RingPoint (t w r γ : ℝ) : Prop extends Saddle t w where
  circle : r^2+γ^2=w^2
  radial : 0.28 < r
  inside : |γ| ≤ 201/500

theorem ring_exists (ht : 38 ≤ t) (hγ : |γ| ≤ 201/500) :
    ∃ w r, RingPoint t w r γ := by
  obtain ⟨w,h⟩ := exists_saddle ht
  have hh := h.left
  have hv : γ^2 ≤ (201/500:ℝ)^2 := (sq_abs γ).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) hγ _)
  have hl : 0.28^2 < w^2-γ^2 := by nlinarith
  have he := Real.sq_sqrt (by linarith : 0 ≤ w^2-γ^2)
  exact ⟨w,_,h,by linarith,by nlinarith [Real.sqrt_nonneg (w^2-γ^2)],hγ⟩

theorem exp_right (h : A*P = x • P) : exp A * P = Real.exp x • P := by
  have hh := duhamel_eval A P (x • 1)
  have hz := duhamel_smul 0 A P (x • 1)
  rw [zero_smul,zero_smul] at hz
  rw [h,Matrix.mul_smul,mul_one,sub_self,hz,Crystal.exp_scalar,Matrix.mul_smul,mul_one] at hh
  exact sub_eq_zero.mp hh.symm

theorem field_sq (h : r^2+γ^2=w^2) :
    field r γ * field r γ = (w^2/4) • (1 : Sq Bool) := by
  ext i j
  cases i <;> cases j <;>
    norm_num [field,flat,up,down,axial,poleBit,Matrix.mul_apply,Fintype.sum_bool,single_apply] <;>
    linarith only [h]

def side (r γ w : ℝ) := (1/2:ℝ) • (1 : Sq Bool) + w⁻¹ • field r γ

theorem field_side (h : r^2+γ^2=w^2) (hw : w ≠ 0) :
    singleField t r γ * side r γ w = (t*w/2) • side r γ w := by
  rw [side,singleField,Matrix.smul_mul,mul_add,Matrix.mul_smul,mul_one,Matrix.mul_smul,
    field_sq h,smul_add,smul_add,smul_smul,smul_smul,smul_smul,smul_smul,smul_smul,add_comm]
  congr 2 <;> field_simp; ring

theorem side_total (r γ w : ℝ) : side r γ w + side r γ (-w) = 1 := by
  rw [side,side,inv_neg,neg_smul,add_add_add_comm,add_neg_cancel,add_zero,← add_smul]
  norm_num

theorem RingPoint.two (h : RingPoint t w r γ) :
    exp (singleField t r γ) =
      Real.exp (t*w/2) • side r γ w + Real.exp (-(t*w)/2) • side r γ (-w) := by
  have hw : 0 < w := by linarith [h.left]
  have hh := exp_right (field_side (t:=t) h.circle hw.ne')
  have hg := exp_right (field_side (t:=t) (w:=-w) (r:=r) (γ:=γ)
    (by rw [neg_sq,h.circle]) (neg_ne_zero.mpr hw.ne'))
  rw [mul_neg] at hg
  rw [← hh,← hg,← mul_add,side_total,mul_one]

end Crown
end Plaquette
