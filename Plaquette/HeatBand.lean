module

public import Plaquette.MidModes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Mixed fluctuation, midpoint and the row of an arbitrary finite heat circle. -/
@[expose] public section
noncomputable section
open Matrix Finset NormedSpace
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


variable {κ : Type} [Fintype κ] [DecidableEq κ]

namespace Time

open Surface
namespace Band
variable {N : ℕ} {β x y z d : ℝ}


variable [Nonempty κ] {H A B : Sq κ} (h : H.IsSymm)
include h

theorem row_ineq (hr : Fits β N) (ha : Aᵀ = A) (hb : Bᵀ = B) (u : Fin (N+1)) (r : ℝ) :
    4*r * fluctuating H β B A ≤ r^2 * state H β (double H A) + row H β B u := by
  rw [fluct_modes h ha hb,sum_rule h ha,row_modes h hb,← mul_div_assoc,← mul_div_assoc,← add_div]
  apply div_le_div_of_nonneg_right _ (positive h _).le
  simp only [Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  linarith only [bilinear_band hr (level h i) (level h j) u (fourier h B i j) (r*fourier h A i j)]

theorem center_ineq (hb : Bᵀ = B) (β : ℝ) (u : Fin (N+1)) :
    80*N * pair H β (β/2) B B ≤ row H β B u := by
  rw [both_modes h hb hb,row_modes h hb,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (positive h _).le
  simp only [Finset.mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  linarith only [mul_le_mul_of_nonneg_right (center_band β (level h i) (level h j) u)
    (sq_nonneg (fourier h B i j))]

end Band


end Time

end Lattice
end Plaquette
