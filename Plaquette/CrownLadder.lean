module

public import Plaquette.CrownField
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Exact oriented ladder operators and the central Casimir on arbitrary finite spin sets. -/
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

abbrev Config (J : Type) := J → Bool
abbrev Block (J : Type) := Sq (Config J)

def poleBit (b : Bool) : ℝ := if b then 1/2 else -(1/2)
def down : Sq Bool := Matrix.single false true 1
def up : Sq Bool := downᵀ
def axial : Sq Bool := diagonal poleBit
def flat : Sq Bool := (1/2 : ℝ) • (up + down)

@[simp] theorem down_tr : downᵀ = up := rfl
@[simp] theorem up_tr : upᵀ = down := transpose_transpose _
@[simp] theorem axial_tr : axialᵀ = axial := diagonal_transpose _
@[simp] theorem flat_tr : flatᵀ = flat := by rw [flat,transpose_smul,transpose_add,
  up_tr,down_tr,add_comm]

theorem down_bracket : down * axial - axial * down = down := by
  ext a b
  cases a <;> cases b <;> norm_num [axial,down,single_apply,mul_diagonal,diagonal_mul,poleBit]

theorem up_bracket : up * down - down * up = (2:ℝ) • axial := by
  ext a b
  cases a <;> cases b <;> norm_num [axial,up,down,single_apply,Matrix.mul_apply,
    Fintype.sum_bool,poleBit]

variable (J)

def low := total J down
def high := total J up
def height := total J axial
def lengthSq := low J * high J + (height J * height J + height J)

@[simp] theorem low_tr : (low J)ᵀ = high J := by rw [low,total_tr,down_tr]; rfl
@[simp] theorem high_tr : (high J)ᵀ = low J := by rw [high,total_tr,up_tr]; rfl
@[simp] theorem height_tr : (height J)ᵀ = height J :=
  (total_tr _ _).trans (congrArg _ axial_tr)
@[simp] theorem length_tr : (lengthSq J)ᵀ = lengthSq J := by simp [lengthSq]

theorem low_h : low J * height J = height J * low J + low J := by
  have h := total_lie J down axial
  rw [down_bracket] at h
  exact (sub_eq_iff_eq_add.mp h).trans (add_comm ..)

theorem high_low : high J * low J - low J * high J = (2:ℝ) • height J := by
  have h := total_lie J up down
  rw [up_bracket,total_smul] at h
  exact h

theorem length_alt : lengthSq J = high J * low J + (height J * height J - height J) := by
  have h := high_low J
  rw [two_smul,sub_eq_iff_eq_add] at h
  rw [lengthSq,h]
  abel

theorem length_comm : Commute (low J) (lengthSq J) := by
  change low J * lengthSq J = lengthSq J * low J
  conv_lhs => rw [length_alt]
  conv_rhs => rw [lengthSq]
  rw [mul_add,mul_sub,← Matrix.mul_assoc,← Matrix.mul_assoc,low_h,
    add_mul,add_mul,add_mul,Matrix.mul_assoc (height J),low_h]
  simp only [mul_add,Matrix.mul_assoc]
  abel

end Crown
end Plaquette
