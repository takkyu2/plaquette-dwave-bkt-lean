module

public import Plaquette.FarCompact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Positive definiteness with prescribed diagonal one for a physical two-point function of contractions. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crystal
namespace Far
open Surface Plaquette.Lattice Time Layer Filter Topology
open Crystal (step)
set_option synthInstance.maxSize 4096
variable {n d : ℕ}

open scoped Matrix.Norms.L2Operator
open Matrix Tensor
variable {κ X : Type} [Fintype κ] [DecidableEq κ] [Fintype X] [DecidableEq X]
variable {μ : Sq κ →ₗ[ℝ] ℝ} (h : Law μ) {A : X → Sq κ} (ha : ∀ x, ‖A x‖ ≤ 1)

def raw (μ : Sq κ →ₗ[ℝ] ℝ) (A : X → Sq κ) (x y : X) := μ (A x * (A y)ᵀ)

include h ha
omit [Fintype X] [DecidableEq X] in
theorem raw_cap (x y : X) : |raw μ A x y| ≤ 1 := by
  refine (h.bound _).trans ?_
  have ht : ‖(A y)ᵀ‖ ≤ 1 := by rw [norm_tr]; exact ha y
  exact (product_le (ha x) ht).trans (by norm_num)

omit [Fintype X] in
theorem raised (x : X) : 0 ≤ reset (raw μ A) x x - raw μ A x x := by
  rw [reset,ite_eq_left rfl]
  exact sub_nonneg.mpr (abs_le.mp (raw_cap h ha _ _)).2

theorem gram : Gram (reset (raw μ A)) := by
  constructor
  · intro x y
    by_cases he : x = y
    · rw [he]
    have ht := h.tr (A y * (A x)ᵀ)
    rw [transpose_mul,transpose_transpose] at ht
    rw [reset,reset,ite_eq_right he,ite_eq_right (Ne.symm he)]
    exact ht
  · intro x; simp [reset]
  intro w
  have ht := h.square (Time.mix w A)ᵀ
  rw [transpose_transpose] at ht
  have he : μ (Time.mix w A * (Time.mix w A)ᵀ) = formOf (raw μ A) w := by
    rw [Time.mix,transpose_sum,Finset.sum_mul]
    simp only [Finset.mul_sum,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,map_sum,
      map_smul,smul_eq_mul,formOf,raw]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [mul_comm (w i)]
  rw [he] at ht
  refine ht.trans (sum_le_sum fun x _ => sum_le_sum fun y _ => ?_)
  by_cases hxy : x = y
  · subst y
    exact mul_le_mul_of_nonneg_left (sub_nonneg.mp (raised h ha _)) (mul_self_nonneg _)
  rw [reset,ite_eq_right hxy]

theorem sum_raise :
    ∑ x, ∑ y, raw μ A x y ≤ ∑ x, ∑ y, reset (raw μ A) x y := by
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  by_cases hx : x = y
  · subst y; exact sub_nonneg.mp (raised h ha _)
  rw [reset,ite_eq_right hx]

end Far
end Crystal
end Plaquette
