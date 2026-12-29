module

public import Plaquette.CrownSimple
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Closure of the group means under normalized real commutators. -/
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

inductive Blend (J : Type) [Fintype J] [DecidableEq J] : Double J → ℝ → Prop
  | groupAt (b : Bool) (A : Sq Bool) (a : ℝ) (h : ‖A‖ ≤ a) : Blend J (group J b A) a
  | plus {Y Z : Double J} {a b : ℝ} (hy : Blend J Y a) (hz : Blend J Z b) :
      Blend J (Y+Z) (a+b)
  | minus {Y Z : Double J} {a b : ℝ} (hy : Blend J Y a) (hz : Blend J Z b) :
      Blend J (Y-Z) (a+b)

variable {B U V : Double J}

theorem Simple.blend (h : Simple B) : Blend J B 1 := by
  obtain ⟨b,A,ha,rfl⟩ := h
  exact .groupAt _ _ _ ha

namespace Blend

theorem tr (h : Blend J U a) : Blend J Uᵀ a := by
  induction h with
  | groupAt b A a h =>
    rw [group_tr]
    exact .groupAt _ _ _ (by rw [norm_tr];exact h)
  | plus _ _ ih ik => rw [transpose_add];exact .plus ih ik
  | minus _ _ ih ik => rw [transpose_sub];exact .minus ih ik

variable [Nonempty J]

theorem norm (h : Blend J U a) : ‖U‖ ≤ a := by
  induction h with
  | groupAt b A a h => exact (norm_group ..).trans h
  | plus _ _ ih ik => exact plus_cap ih ik
  | minus _ _ ih ik => exact minus_cap ih ik

theorem nn (h : Blend J U a) : 0 ≤ a := (norm_nonneg _).trans h.norm

omit [Nonempty J] in
theorem zero (h : 0 ≤ a) : Blend J 0 a := by
  have hv : group J false 0 = 0 := by simp [group,mean,total]
  rw [← hv]
  exact .groupAt _ _ _ (by simp [h])

theorem bracket (h : Blend J U a) (k : Blend J V b) :
    Blend J (spinLie (pop J) U V) (2*a*b) := by
  induction h with
  | groupAt c A a ha =>
    induction k with
    | groupAt d D b hb =>
      rw [group_lie]
      have ht := mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 2))
        hb (norm_nonneg _) (mul_nonneg (by norm_num) ((norm_nonneg _).trans ha))
      split
      · exact .groupAt _ _ _ ((lie_norm ..).trans ht)
      exact zero (le_trans (by positivity) ht)
    | plus _ _ ih ik =>
      rw [spinLie,lie_add,smul_add,mul_add];exact .plus ih ik
    | minus _ _ ih ik =>
      rw [spinLie,lie_sub,smul_sub,mul_add];exact .minus ih ik
  | plus _ _ ih ik =>
    rw [spinLie,lie_both,smul_add,mul_add,add_mul];exact .plus ih ik
  | minus _ _ ih ik =>
    rw [spinLie,lie_diff,smul_sub,mul_add,add_mul];exact .minus ih ik

theorem small (h : Blend J U a) (k : Blend J V b) :
    ‖lie U V‖ ≤ 2*a*b / pop J := by
  rw [undo_spin J,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (pop_pos J)),
    inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (h.bracket k).norm (pop_pos J).le

end Blend

end Crown
end Plaquette
