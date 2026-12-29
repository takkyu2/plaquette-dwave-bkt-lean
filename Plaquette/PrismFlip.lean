module

public import Plaquette.PrismHops
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! The two spin orders cancel the minus sign from the two hopping directions. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seven
open Tensor Matrix
namespace Prism

variable {U d μ t α E : ℝ} {x y : Vec}
    (u : Verified (h U d μ t α) x y E)
    {W : Op Orb} (w : FunctionOf (energy (h U d μ t α) E) W)
include u w
variable (r c j b q k z : Bool)

theorem crossing_component :
    componentPair x y W r true false false true c j b q k z =
      if c = false ∧ q = true ∧ k = !j ∧ z = !b then
        read x y W (!j,2) * read x y W (orbitalAt r j,2)
      else 0 := by
  rw [componentPair,other_entry u w,forward_entry u w]
  by_cases e : c = false ∧ q = true ∧ k = !j ∧ z = !b
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := e
    cases r <;> cases b <;> simp [orbitalAt,ε]
  · have g : ¬(q = true ∧ c = false ∧ j = !k ∧ b = !z) := by
      rintro ⟨rfl,rfl,rfl,rfl⟩
      exact e (by simp)
    simp [e,g]

theorem crossing_cost :
    cost x y r true false false true W =
      ∑ j, 2 * (read x y W (!j,2) * read x y W (orbitalAt r j,2)) := by
  rw [cost_expand]
  simp only [crossing_component u w,Fintype.sum_bool]
  simp [two_mul,add_assoc]

omit u in
theorem reverse_cost (x y : Vec) :
    cost x y r false true true false W = cost x y r true false false true W := by
  rw [cost,cost,br_comm,act_adj,w.symm.eq]

end Prism

end Seven
end Plaquette
