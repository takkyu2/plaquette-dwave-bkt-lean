module

public import Plaquette.PairCar
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Quadratic costs in the real space of crossing histories. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Surface
open Tensor Mirror
open scoped Kronecker


namespace Phase
variable {I : Type} [Fintype I]


def size (x : I → ℝ) := x ⬝ᵥ x
def Small (x : I → ℝ) (r z : ℝ) := size x ≤ r^2*z

theorem size_pos (x : I → ℝ) : 0 ≤ size x := quad_self x

theorem size_sum (x : I → ℝ) : size x = ∑ i, x i ^ 2 := by simp only [size,dotProduct,sq]

theorem transpose_dot (A : Sq I) (x y : I → ℝ) :
    (Aᵀ *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (A *ᵥ y) := by rw [mulVec_transpose,dotProduct_mulVec]

theorem mul_dot (f x y : I → ℝ) : (f*x) ⬝ᵥ y = x ⬝ᵥ (f*y) :=
  sum_congr rfl fun _ _ => by simp only [Pi.mul_apply]; ring

theorem cost_transpose (A : Sq I) (x : I → ℝ) :
    size (Aᵀ *ᵥ x) - size (A *ᵥ x) = x ⬝ᵥ ((A*Aᵀ - Aᵀ*A) *ᵥ x) := by
  rw [size,size,← gram_quad,← gram_quad,transpose_transpose,sub_mulVec,dotProduct_sub]

variable {x y : I → ℝ} {r s z : ℝ}

theorem Small.pair (h : Small x r z) (k : Small y s z) (hr : 0 ≤ r) (hs : 0 ≤ s) (hz : 0 ≤ z) :
    |x ⬝ᵥ y| ≤ r*s*z := by
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs]
  have he : (x ⬝ᵥ y)^2 ≤ size x * size y := by
    rw [size_sum,size_sum]
    exact sum_mul_sq_le_sq_mul_sq univ x y
  exact he.trans ((mul_le_mul h k (size_pos y) (by positivity)).trans_eq (by ring))

theorem damp (f x : I → ℝ) (hf : ∀ i, |f i| ≤ 1) : size (f*x) ≤ size x := by
  rw [size_sum,size_sum]
  refine sum_le_sum fun i _ => ?_
  rw [Pi.mul_apply,mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (by simpa using pow_le_pow_left₀ (abs_nonneg _) (hf i) 2)

def sn (α : ℝ) (j : I → ℝ) : I → ℝ := fun i => Real.sin (α*j i)
def cs (α : ℝ) (j : I → ℝ) : I → ℝ := fun i => Real.cos (α*j i)

theorem Small.sin (h : Small x r z) (α : ℝ) (j : I → ℝ) :
    Small (sn α j * x) r z := (damp _ _ (fun _ => Real.abs_sin_le_one _)).trans h

theorem missing (α : ℝ) (j x : I → ℝ) :
    size (x - cs α j * x) ≤ 2*(size x - x ⬝ᵥ (cs α j * x)) := by
  have ht := damp (cs α j) x (fun _ => Real.abs_cos_le_one _)
  simp only [size,sub_dotProduct,dotProduct_sub,dotProduct_comm (cs α j * x) x] at ht ⊢
  linarith only [ht]

theorem small_angle (hu : 0 < r) (hr : r ≤ 0.001) :
    3.99*r ≤ Real.sin (4*r) ∧ |Real.cos (4*r) - 1| ≤ 8*r^2 := by
  constructor
  · refine le_trans ?_ (Real.sin_ge_sub_cube (by positivity))
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu.le hr 2) hu.le,hu]
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.cos_le_one _)),
      show (4*r:ℝ) = 2*(2*r) by ring,Real.cos_two_mul]
    have hh : Real.sin (2*r)^2 ≤ (2*r)^2 :=
      sq_le_sq.mpr Real.abs_sin_le_abs
    linarith only [hh,Real.sin_sq_add_cos_sq (2*r)]

end Phase

end Surface
end Plaquette
