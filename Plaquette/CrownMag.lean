module

public import Plaquette.CrownLadder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Magnetic weight projectors and the exact transport of the lowering operator. -/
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

theorem post_diag (i : J) (w : κ → ℝ) :
    atLeaf i (diagonal w) = diagonal (fun a => w (a i)) := by
  ext a b
  rw [atLeaf_eq,post_entry,diagonal_apply,diagonal_apply]
  by_cases h : a = b
  · subst b; simp
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  rw [ite_eq_right h]
  by_cases hi : j = i
  · subst j;simp [hj]
  rw [prod_eq_zero (mem_erase.mpr ⟨hi,mem_univ j⟩) (by simp [hj]),mul_zero]

theorem diag_total (J : Type) [Fintype J] [DecidableEq J] (w : κ → ℝ) :
    total J (diagonal w) = diagonal (fun a => ∑ i : J, w (a i)) := by
  ext a b
  by_cases h : a = b
  · subst b;simp [total,Matrix.sum_apply,post_diag]
  simp [total,Matrix.sum_apply,post_diag,h]

variable (J)
def count (a : Config J) := (univ.filter fun i => a i = true).card
def stepW (k : ℕ) : Block J := diagonal (fun a => if count J a = k then 1 else 0)

omit [DecidableEq J] in
theorem count_le (a : Config J) : count J a ≤ Fintype.card J := card_le_univ _

omit [DecidableEq J] in
theorem height_value (a : Config J) :
    ∑ i, poleBit (a i) = pole (Fintype.card J) (count J a) := by
  have he (b : Bool) : poleBit b = (if b = true then (1:ℝ) else 0) - 1/2 := by
    cases b <;> norm_num [poleBit]
  simp only [he,sum_sub_distrib,sum_boole,sum_const,card_univ,nsmul_eq_mul,pole,count]
  ring

theorem height_diag :
    height J = diagonal (fun a => pole (Fintype.card J) (count J a)) := by
  simp only [height,axial,diag_total,height_value]

theorem lower_entry (a b : Config J) (hh : low J a b ≠ 0) :
    count J b = count J a + 1 := by
  have h := congrFun (congrFun (low_h J) a) b
  rw [height_diag,mul_diagonal,Matrix.add_apply,diagonal_mul,mul_comm (low J a b),
    ← add_one_mul] at h
  have hh' := mul_right_cancel₀ hh h
  unfold pole at hh'
  suffices (count J b : ℝ) = (count J a : ℝ) + 1 by exact_mod_cast this
  linarith

theorem transport (k : ℕ) : stepW J k * low J = low J * stepW J (k+1) := by
  ext a b
  rw [stepW,stepW,mul_diagonal,diagonal_mul]
  by_cases h : low J a b = 0
  · simp [h]
  simp [lower_entry J a b h,mul_comm]

theorem step_axis (k : ℕ) :
    stepW J k * height J = pole (Fintype.card J) k • stepW J k := by
  ext a b
  rw [height_diag,stepW,mul_diagonal,diagonal_apply,Matrix.smul_apply,diagonal_apply]
  by_cases h : a=b
  · subst b;by_cases hk : count J a=k <;> simp [hk]
  simp [h]

omit [DecidableEq J] in
theorem step_total : ∑ k ∈ range (Fintype.card J + 1), stepW J k = 1 := by
  ext a b
  rw [Matrix.sum_apply]
  by_cases h : a=b
  · subst b
    simp [stepW,mem_range,Nat.lt_succ_of_le (count_le J a)]
  simp [stepW,h]

omit [DecidableEq J] in
theorem step_top : stepW J (Fintype.card J+1) = 0 := by
  have hh (a : Config J) : count J a ≠ Fintype.card J+1 := by have := count_le J a;omega
  simp [stepW,hh]

theorem step_trace (k : ℕ) : (stepW J k).trace = ((univ.filter fun a => count J a = k).card:ℝ) := by
  simp [stepW,trace,sum_boole]

end Crown
end Plaquette
