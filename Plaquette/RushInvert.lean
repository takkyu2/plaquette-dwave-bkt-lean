module

public import Plaquette.RushSum
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A controlled odd inverse from a nearby Majorana involution. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Charge
open Matrix NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {ι κ J : Type} [Fintype κ] [DecidableEq κ]
  {A B C D X Y W H : CM κ} {K R a b t u v : ℝ} {s : Bool} {z : ℂ}

theorem undo (hD : D*D = 1) (hd : ‖D‖ ≤ 1) (hx : ‖X-D‖ ≤ 1/4) :
    ∃ Y, X*Y=1 ∧ Y*X=1 ∧ ‖Y‖ ≤ 2 := by
  have he : ‖1-X*D‖ ≤ 1/4 := by
    rw [norm_sub_rev,← show (X-D)*D = X*D-1 by rw [sub_mul,hD]]
    exact (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) hd).trans hx)
  let U := Units.oneSub (1-X*D) (he.trans_lt (by norm_num))
  have hu : (U : CM κ) = X*D := by
    change 1-(1-X*D) = _
    simp
  let Y := D * (↑U⁻¹:CM κ)
  have h₁ : X*Y = 1 := by rw [show X*Y = X*D*(↑U⁻¹:CM κ) from (Matrix.mul_assoc ..).symm,← hu];simp
  have h₂ : Y*X = 1 := mul_eq_one_comm.mp h₁
  have hl : ‖1-D*X‖ ≤ 1/4 := by
    rw [norm_sub_rev,← show D*(X-D) = D*X-1 by rw [mul_sub,hD]]
    exact (norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) hd).trans hx)
  have hv := norm_mul_le (1-D*X) Y
  rw [sub_mul,one_mul,Matrix.mul_assoc,h₁,mul_one] at hv
  refine ⟨Y,h₁,h₂,?_⟩
  linarith [hv.trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _)),norm_sub_norm_le Y D]

variable [Fintype J] {E : J → CM κ}
theorem inverse_cost (h₁ : X*Y=1) (h₂ : Y*X=1) (hy : ‖Y‖ ≤ 2) :
    variation E true Y ≤ 4 * variation E true X := by
  rw [variation,variation,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  have he : kick true (E i) Y = Y * kick true (E i) X * Y := by
    rw [odd_kick,odd_kick,mul_add,add_mul,← Matrix.mul_assoc Y X,h₂,one_mul,
      Matrix.mul_assoc,Matrix.mul_assoc _ X,h₁,mul_one,add_comm]
  rw [he]
  refine (norm_mul_le ..).trans ((mul_le_mul (norm_mul_le ..) hy (norm_nonneg _)
    (by positivity)).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_right hy (norm_nonneg (kick true (E i) X))]

end Charge
end Plaquette
