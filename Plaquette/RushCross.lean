module

public import Plaquette.RushLeib
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A two-derivative bound with both cross terms kept separate. -/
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

theorem err_pair (b p s : Bool) (X Y A : CM κ) :
    err p s (if b then X-Y else X+Y) A ≤ err p s X A + err p s Y A := by
  unfold err
  rw [kick_flip _ _ A,kick_flip _ X A,kick_flip _ Y A]
  cases b
  · rw [ite_eq_right (by decide),kick_add]
    exact norm_add_le ..
  simp only [ite_true]
  rw [show kick (p && s) A (X-Y) = kick (p && s) A X - kick (p && s) A Y by
    cases (p && s) <;> simp [mul_sub,sub_mul] <;> abel]
  exact norm_sub_le ..

theorem cross_bound (p q s : Bool) (A B : CM κ) (hx : ‖X‖ ≤ 1) (hy : ‖Y‖ ≤ 1) :
    pairCost (p ^^ q) s (X*Y) B A ≤
      (pairCost q s Y B A + err p s X A * ‖kick q Y B‖) +
      (‖kick p X B‖ * err q s Y A + pairCost p s X B A) := by
  have ht : kick (p ^^ q) (X*Y) B = if q then X*kick q Y B - kick p X B*Y
      else X*kick q Y B + kick p X B*Y := by
    cases p <;> cases q <;> simp <;> noncomm_ring
  rw [pairCost,ht]
  refine (err_pair ..).trans (add_le_add ?_ ?_)
  · rw [show (!(p ^^ q)) = (p ^^ (!q)) by cases p <;> cases q <;> rfl]
    exact (leib ..).trans (add_le_add (mul_le_of_le_one_left (err_nn ..) hx) le_rfl)
  rw [show (!(p ^^ q)) = ((!p) ^^ q) by cases p <;> cases q <;> rfl]
  exact (leib ..).trans (add_le_add le_rfl (mul_le_of_le_one_right (err_nn ..) hy))

end Charge
end Plaquette
