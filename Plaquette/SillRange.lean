module

public import Plaquette.SillMix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing

/-! Apply the three-sector inequalities to the symmetric part of the deformed Gibbs exponent. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

open Matrix Tensor NormedSpace Local Cellar.Duo Square
namespace Alcove
set_option synthInstance.maxSize 4096
variable {τ : Type} [Fintype τ] [DecidableEq τ] {n r m q : ℕ}
    {l : Levels} {U d β g lam b : ℝ} {j k : ℤ}
    {f : Amplify (Space n r m) τ} {V : Bond n → Sq τ} {Y : Sq τ}

open Net Charge.Ladder

abbrev Indices (n r m : ℕ) := RealIndex n r m × Bool

def Enough (c : Cell (Square.Orb r m) (Inside r m q) (Channel m q)) (β : ℝ) (n : ℕ) :=
  2 * Charge.ceiling (rateAt c β) ^ 3 ≤ Charge.count (Modes n r m)

variable {c : Cell (Square.Orb r m) (Inside r m q) (Channel m q)} {w a : LinkField n}
  {Z : Sq (Indices n r m)}

theorem regularity (hn : Enough c β n) (hw : ∀ e, ‖actual w a e‖ ≤ 32768)
    (he : Z = (-β) • ((doubled n r m).op (H c n) + ∑ e, changeEdge c w a e)) :
    (∀ j, Commute (slice (doubled n r m) j) Z) ∧
    smoothness (weights (doubled n r m) Z) (Fintype.card (Modes n r m)) := by
  rw [doubled_op,← real_full] at he
  rw [he]
  constructor
  · intro j
    rw [slice_doubled]
    exact real_slide (full_still ..)
  have he' : weights (doubled n r m) (realH (full c β (actual w a))) =
      (fun j => (exp (realH (full c β (actual w a))) *
        realH (pane (Modes n r m) j)).trace) := by
    funext j
    rw [weights,slice_doubled]
    rfl
  rw [he']
  exact second c β _ hw hn

end Alcove
end Plaquette
