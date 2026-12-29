module

public import Plaquette.IrisShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! All diagonal correlations agree on the four-site array before taking limits. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Iris
open Matrix NormedSpace Filter Topology
set_option synthInstance.maxSize 4096
variable {n r m q : ℕ} {β : ℝ}

namespace Four
open Square

theorem perm_fixed (r m q : ℕ) (U d g lam μ : ℝ) (b : Bool) (w : ZMod (m+1)) :
    Fixed (perm b w r) (model r m q U d g lam μ) := by
  refine ⟨fun _ => rfl,?_,shiftWire b w q,fun _ e => shifted b w _ _ _ e⟩
  intro n x
  apply links _ (shiftIn b w r q)
  rintro (⟨z,a,e⟩|⟨z,i,j,l⟩|⟨a,i,e⟩)
  · left; cases e <;> rfl
  · cases b
    · left; rfl
    right; rfl
  exact Or.inl (shifted b w _ _ _ e)

theorem equal (r m q : ℕ) (U d g lam μ β : ℝ) :
    EqualDiagonal (model r m q U d g lam μ) (corner r) β := by
  intro n x y i j
  obtain ⟨b,w,rfl⟩ := hit i j
  refine diagonal_move (perm_fixed r m q U d g lam μ b w) ?_
  intro z
  exact rawPair _ _ _

end Four

end Iris
end Plaquette
