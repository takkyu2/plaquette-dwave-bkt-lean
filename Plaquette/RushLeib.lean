module

public import Plaquette.RushSum
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Leibniz bounds for the first and second graded commutators of a monomial. -/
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

def err (p q : Bool) (A X : CM κ) := ‖kick (p && q) A X‖
def pairCost (p s : Bool) (X B A : CM κ) := err (!p) s (kick p X B) A
theorem err_nn (p q : Bool) (A X : CM κ) : 0 ≤ err p q A X := norm_nonneg _
theorem pair_nn (p s : Bool) (X B A : CM κ) : 0 ≤ pairCost p s X B A := norm_nonneg _

theorem leib (p q s : Bool) (X Y A : CM κ) :
    err (p ^^ q) s (X*Y) A ≤
      ‖X‖ * err q s Y A + err p s X A * ‖Y‖ := by
  have hl := norm_mul_le X (kick (q && s) Y A)
  have hr := norm_mul_le (kick (p && s) X A) Y
  unfold err
  by_cases h : (q && s) = true
  · rw [show kick ((p ^^ q) && s) (X*Y) A =
      X * kick (q && s) Y A - kick (p && s) X A * Y by
        cases p <;> cases q <;> cases s <;> simp_all <;> noncomm_ring]
    exact (norm_sub_le ..).trans (add_le_add hl hr)
  rw [show kick ((p ^^ q) && s) (X*Y) A =
      X * kick (q && s) Y A + kick (p && s) X A * Y by
        cases p <;> cases q <;> cases s <;> simp_all <;> noncomm_ring]
  exact (norm_add_le ..).trans (add_le_add hl hr)

theorem lite (p q s : Bool) (A : CM κ) (hx : ‖X‖ ≤ 1) (hy : ‖Y‖ ≤ 1) :
    err (p ^^ q) s (X*Y) A ≤ err q s Y A + err p s X A :=
  (leib ..).trans (add_le_add (mul_le_of_le_one_left (err_nn ..) hx)
    (mul_le_of_le_one_right (err_nn ..) hy))

end Charge
end Plaquette
