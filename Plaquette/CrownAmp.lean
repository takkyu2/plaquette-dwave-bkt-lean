module

public import Plaquette.CrownNote
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Total height is conserved by the two-group exponent. -/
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

open Plaquette.Lattice
variable {μ : Sq κ →ₗ[ℝ] ℝ} {a b c d ε : ℝ}

variable {K X Y B U V : Double J} {s z : ℝ} {l p : ℕ}

def balanceAxis (J : Type) [Fintype J] [DecidableEq J] :=
  pop J • (group J false axial + group J true axial)

theorem axial_up : lie axial up = up := by
  have hh := lie_tr down axial
  rw [down_tr,axial_tr,← lie_flip,show lie down axial = down from down_bracket,down_tr] at hh
  simpa using hh.symm

theorem axial_ladder (d : Bool) : lie axial (ladder d) = (degree d:ℝ) • ladder d := by
  cases d
  · simp only [degree,ladder,Bool.false_eq_true,ite_false,Int.cast_neg,Int.cast_one,
      neg_one_smul,lie_flip axial down,show lie down axial = down from down_bracket]
  simp [degree,ladder,axial_up]

variable (J) [Nonempty J]
theorem balance_lie (c : Bool) (A : Sq Bool) :
    lie (balanceAxis J) (group J c A) = group J c (lie axial A) := by
  rw [balanceAxis,lie_scale,lie_both,smul_add]
  change spinLie (pop J) (group J false axial) (group J c A) +
    spinLie (pop J) (group J true axial) (group J c A) = _
  cases c <;> simp [group_lie]

theorem balance_ladder (c d : Bool) :
    lie (balanceAxis J) (group J c (ladder d)) = (degree d:ℝ) • group J c (ladder d) := by
  rw [balance_lie,axial_ladder,group_scale]

theorem balance_axis (c : Bool) : lie (balanceAxis J) (group J c axial) = 0 := by
  rw [balance_lie,lie_eq_zero (Commute.refl _)]
  simp [group,mean,total]

theorem balance_product (c d : Bool) :
    lie (balanceAxis J) (group J c (ladder d) * group J (!c) (ladder (!d))) = 0 := by
  rw [lie_mul,balance_ladder,balance_ladder,degree_flip,Int.cast_neg,Matrix.smul_mul,
    Matrix.mul_smul,neg_smul,add_neg_cancel]

theorem conservation (t q γ : ℝ) : Commute (engine J t q γ) (balanceAxis J) := by
  apply Commute.symm
  apply sub_eq_zero.mp
  change lie _ _ = 0
  have ha := balance_product J false true
  have hb := balance_product J false false
  simp only [ladder,Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_true,ite_false] at ha hb
  rw [engine,cross,group_tr,group_tr,up_tr]
  simp only [lie_smul,lie_add,lie_sub,ha,hb,balance_axis,lie_mul,
    lie_eq_zero (Commute.one_right (balanceAxis J)),zero_mul,mul_zero,zero_add,sub_zero,smul_zero]

end Crown
end Plaquette
