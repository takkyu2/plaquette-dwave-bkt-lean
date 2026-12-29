module

public import Plaquette.RushFerm
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Finite constants in the smoothed charge identity. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Charge
open Matrix NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {ι κ J : Type} [Fintype κ] [DecidableEq κ]
  {A B C D X Y W H : CM κ} {K R a b t u v : ℝ} {s : Bool} {z : ℂ}

variable [Fintype ι] {E A₀ B₀ : ι × Bool → CM κ} {C₀ : ι → CM κ}

def ceiling (K : ℝ) :=
  2 + Real.exp ((width K)⁻¹^2) + 8 * cost 0 (K*width K) + cost (width K)⁻¹ (K*width K)

theorem costs (K : ℝ) :
    2 ≤ ceiling K ∧ Real.exp ((width K)⁻¹^2) ≤ ceiling K ∧
    8 * cost 0 (K*width K) ≤ ceiling K ∧ cost (width K)⁻¹ (K*width K) ≤ ceiling K := by
  have hh := Real.exp_pos ((width K)⁻¹^2)
  have hu := cost_nn 0 (K*width K)
  have hv := cost_nn (width K)⁻¹ (K*width K)
  unfold ceiling
  constructor
  · linarith
  exact ⟨by linarith,by linarith,by linarith⟩

def Modest (E : ι × Bool → CM κ) (R : ℝ) (A : CM κ) :=
  ‖A‖ ≤ R ∧ variation E true A ≤ R

structure Kit (H : CM κ) (E A B : ι × Bool → CM κ) (C : ι → CM κ) (R : ℝ) : Prop where
  orbit : Orbit E
  low : 1 ≤ R
  paid : ∀ i, Modest E R (A i)
  passed : ∀ i, Modest E R (B i)
  last : ∀ i, Modest E R (C i)
  total : ∀ i, (A (i,false)+A (i,true))*C i = 1
  shift : ∀ i, exp H * A i = B i * exp H
  control : ∀ X, variation B false X ≤ R * variation E false X

variable [Nonempty κ]

theorem Fast.saved (h : Fast H E K) (i : ι × Bool) (b : ℝ) :
    ‖smooth (width K) b H (E i)‖ ≤ Real.exp (b^2) ∧
    variation E true (smooth (width K) b H (E i)) ≤ cost b (K*width K) := by
  exact ⟨(smooth_norm h.herm ..).trans
    (mul_le_of_le_one_right (Real.exp_pos _).le (h.norm i)),
    (inner_cost h.herm h.rate h.nn (width_pos h.nn) ..).trans
      (mul_le_of_le_one_right (cost_nn ..) (h.var i))⟩

end Charge
end Plaquette
