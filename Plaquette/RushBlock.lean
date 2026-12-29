module

public import Plaquette.RushCross
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A parallel family of translated words has a uniform first and second variation budget. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Charge
open Matrix NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {ι κ J : Type} [Fintype κ] [DecidableEq κ]
  {A B C D X Y W H : CM κ} {K R a b t u v : ℝ} {s : Bool} {z : ℂ}

variable [Fintype ι] [Fintype J] {E : J → CM κ} {X₀ Y₀ : ι → CM κ} {p q r : Bool}

structure Chain (E : J → CM κ) (p : Bool) (X : ι → CM κ) (a : ℝ) : Prop where
  nn : 0 ≤ a
  norm : ∀ i, ‖X i‖ ≤ 1
  row : ∀ i, ∑ j, ‖kick p (X i) (E j)‖ ≤ a
  col : ∀ j, ∑ i, ‖kick p (X i) (E j)‖ ≤ a
  first : ∀ s A, ∑ i, err p s (X i) A ≤ a * variation E s A
  second : ∀ s A, ∑ i, ∑ j, pairCost p s (X i) (E j) A ≤ a^2 * variation E s A

theorem kick_mul (p q : Bool) (A : CM κ) (hx : ‖X‖ ≤ 1) (hy : ‖Y‖ ≤ 1) :
    ‖kick (p ^^ q) (X*Y) A‖ ≤ ‖kick q Y A‖ + ‖kick p X A‖ := by
  simpa only [err,Bool.and_true] using lite p q true A hx hy

theorem Chain.core (hx : Chain E p X₀ a) (hy : Chain E q Y₀ b) (s : Bool) (A : CM κ) :
    ∑ i, ∑ j, err p s (X₀ i) A * ‖kick q (Y₀ i) (E j)‖ ≤
    a*b * variation E s A := by
  refine le_trans (b:=∑ i, err p s (X₀ i) A * b) ?_ ?_
  · refine sum_le_sum fun i _ => ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hy.row i) (err_nn ..)
  rw [← Finset.sum_mul]
  exact (mul_le_mul_of_nonneg_right (hx.first s A) hy.nn).trans_eq (by ring)

theorem Chain.join (hx : Chain E p X₀ a) (hy : Chain E q Y₀ b) (s : Bool) (A : CM κ) :
    ∑ i, ∑ j, pairCost (p ^^ q) s (X₀ i*Y₀ i) (E j) A ≤
      (a+b)^2 * variation E s A := by
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ =>
    cross_bound p q s A (E j) (hx.norm i) (hy.norm i)).trans ?_
  simp only [Finset.sum_add_distrib,mul_comm ‖kick p _ _‖ (err q _ _ _)]
  linarith only [hx.second s A,hy.second s A,hx.core hy s A,hy.core hx s A]

end Charge
end Plaquette
