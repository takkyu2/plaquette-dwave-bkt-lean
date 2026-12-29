module

public import Plaquette.RoseShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Bilinear error estimate using the lifted operator norm. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Tensor
namespace Rose
set_option synthInstance.maxSize 4096

open Matrix Mirror Filter Topology Grove
open scoped Matrix.Norms.L2Operator

variable {E κ C α : Type} [Fintype κ] [Fintype C] [DecidableEq C]
    [Fintype E] [DecidableEq E] {l : List α} {f : E → Bool → Signal C α}
    {q : ℝ} {u v : Line E} {n : ℕ}

theorem norm_col (x y : κ → ℝ) :
    ‖Birch.col x ⬝ᵥ star (Birch.col y)‖ = |x ⬝ᵥ y| := by
  have he : Birch.col x ⬝ᵥ star (Birch.col y) = ((x ⬝ᵥ y:ℝ) : ℂ) := by
    simp [Birch.col,dotProduct]
  rw [he,Complex.norm_real,Real.norm_eq_abs]

theorem positive_dot (x : κ → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

theorem dot_estimate [DecidableEq κ] (A : Sq κ) (x y : κ → ℝ) {Q : ℝ} (ha : ‖liftR A‖ ≤ Q) :
    |(A *ᵥ x) ⬝ᵥ y| ≤ Q * ((x ⬝ᵥ x + y ⬝ᵥ y) / 2) := by
  have he := bilinear (liftR A) (Birch.col x) (Birch.col y)
  rw [Birch.apply_col,norm_col,norm_col,norm_col,abs_of_nonneg (positive_dot x),
    abs_of_nonneg (positive_dot y)] at he
  have hx := positive_dot x
  have hy := positive_dot y
  have hq := (norm_nonneg _).trans ha
  apply le_of_sq_le_sq _ (by positivity)
  refine he.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ha 2) hx) hy).trans ?_)
  linarith only [mul_nonneg (sq_nonneg Q) (sq_nonneg (x ⬝ᵥ x - y ⬝ᵥ y))]

end Rose
end Surface
end Plaquette
