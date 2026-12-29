module

public import Plaquette.RiserReal
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Three-sector inequalities in the doubled real representation of a Hermitian perturbation. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Charge
open Matrix NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {ι κ J : Type} [Fintype κ] [DecidableEq κ]
  {A B C D X Y W H : CM κ} {K R a b t u v : ℝ} {s : Bool} {z : ℂ}

namespace Ladder
variable {S I E : Type} [Fintype S] [DecidableEq S] [Fintype I] [Fintype E]
  {n : ℕ} (c : Cell S I E) (β : ℝ) (w : Bond n → ℂ)

set_option synthInstance.maxSize 4096

def smoothness (f : ℤ → ℝ) (N : ℕ) :=
  (∀ j : ℤ, (N:ℝ)/4 ≤ j → f j ^ 2 ≤ 64 * f (j-1) * (f (j+1) + f j)) ∧
  (∀ j : ℤ, (N:ℝ)/4 ≤ (N:ℝ)-j → f j ^ 2 ≤ 64 * f (j+1) * (f (j-1) + f j))

theorem second (hw : ∀ e, ‖w e‖ ≤ 32768)
    (hn : 2 * ceiling (rateAt c β) ^ 3 ≤ count (Mode n S))
    [Nonempty (Mode n S)] :
    smoothness (fun j => (exp (realH (full c β w)) * realH (pane _ j)).trace)
      (Fintype.card (Mode n S)) := by
  have hf := accelerate c β w hw
  have hs := full_still c β w
  have he (j : ℤ) := twice_mass hf.herm j (hs j)
  simp only [smoothness,he]
  constructor
  · intro j hj
    linarith only [right hf hs hn j hj]
  intro j hj
  linarith only [left hf hs hn j hj]

end Ladder
end Charge
end Plaquette
