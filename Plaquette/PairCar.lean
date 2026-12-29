module

public import Plaquette.DeleteCar
public import Plaquette.Forms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity

/-! Bound on the commutator of a pair contraction and its transpose on the entire history space. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Surface
open Tensor Mirror
open scoped Kronecker


variable {C α : Type} [Fintype C] [DecidableEq C]


omit [DecidableEq C] in
theorem pair_expand (x y u v : Sq C) :
    x*y * (u*v)ᵀ - (u*v)ᵀ * (x*y) =
      x * anti y vᵀ * uᵀ - x * vᵀ * anti y uᵀ + anti x vᵀ * uᵀ * y - vᵀ * anti x uᵀ * y := by
  rw [transpose_mul]
  unfold anti
  noncomm_ring

structure Ortho (X Y : α → Sq C) (d : ℝ) : Prop where
  pos : 0 ≤ d
  cross : ∀ i j, anti (X i) (Y j)ᵀ = 0
  left : ∀ i, anti (X i) (X i)ᵀ = d • (1:Sq C)
  right : ∀ i, anti (Y i) (Y i)ᵀ = d • (1:Sq C)
  diffL : ∀ i j, i ≠ j → anti (X i) (X j)ᵀ = 0
  diffR : ∀ i j, i ≠ j → anti (Y i) (Y j)ᵀ = 0

namespace Ortho

variable {X Y : α → Sq C} {d : ℝ} (h : Ortho X Y d)
include h

theorem reverse (i j : α) : anti (Y i) (X j)ᵀ = 0 := by
  have he := congrArg Matrix.transpose (h.cross j i)
  rwa [anti,transpose_add,transpose_mul,transpose_mul,transpose_transpose,transpose_zero] at he

theorem distinct (i j : α) (hi : i ≠ j) :
    X i * Y i * (X j * Y j)ᵀ - (X j * Y j)ᵀ * (X i * Y i) = 0 := by
  rw [pair_expand,h.cross,h.reverse,h.diffL _ _ hi,h.diffR _ _ hi]; simp

theorem diag (i : α) :
    X i * Y i * (X i * Y i)ᵀ - (X i * Y i)ᵀ * (X i * Y i) =
      d • (d • (1:Sq C) - (X i)ᵀ * X i - (Y i)ᵀ * Y i) := by
  have he := h.left i
  rw [anti,← eq_sub_iff_add_eq] at he
  rw [pair_expand,h.cross,h.reverse,h.left,h.right,Matrix.mul_smul,mul_one,
    Matrix.smul_mul,he,mul_zero,sub_zero,zero_mul,zero_mul,add_zero,Matrix.mul_smul,
    mul_one,Matrix.smul_mul,smul_sub,smul_sub,smul_sub]

variable [Fintype α]

def collect (X Y : α → Sq C) (f : α → ℝ) := ∑ i, f i • (X i * Y i)

theorem collect_comm (f : α → ℝ) :
    collect X Y f * (collect X Y f)ᵀ - (collect X Y f)ᵀ * collect X Y f =
      ∑ i, (f i ^ 2 * d) • (d • (1:Sq C) - (X i)ᵀ * X i - (Y i)ᵀ * Y i) := by
  simp only [collect,transpose_sum,transpose_smul]
  rw [Finset.sum_mul,Finset.mul_sum univ (fun i => f i • (X i * Y i)),← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum,Finset.sum_mul,← sum_sub_distrib]
  simp only [Matrix.mul_smul,Matrix.smul_mul,smul_smul,mul_comm _ (f i),← smul_sub]
  rw [sum_eq_single i]
  · rw [h.diag,sq,smul_smul]
  · intro j _ hj
    rw [h.distinct _ _ (Ne.symm hj),smul_zero]
  · simp

theorem upper (f : α → ℝ) (x : C → ℝ) :
    x ⬝ᵥ ((collect X Y f * (collect X Y f)ᵀ - (collect X Y f)ᵀ * collect X Y f) *ᵥ x) ≤
      (∑ i, f i ^ 2 * d^2) * (x ⬝ᵥ x) := by
  rw [h.collect_comm,sum_mulVec,dotProduct_sum,Finset.sum_mul]
  apply sum_le_sum
  intro i _
  rw [smul_mulVec,dotProduct_smul,smul_eq_mul,sub_mulVec,sub_mulVec,smul_mulVec,
    one_mulVec,dotProduct_sub,dotProduct_sub,dotProduct_smul,smul_eq_mul,gram_quad,gram_quad,
    sq d,← mul_assoc, mul_assoc (_ * d) d]
  exact mul_le_mul_of_nonneg_left (by linarith only [quad_self (X i *ᵥ x),quad_self (Y i *ᵥ x)])
    (mul_nonneg (sq_nonneg _) h.pos)

end Ortho

end Surface
end Plaquette
