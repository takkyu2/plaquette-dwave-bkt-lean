module

public import Plaquette.RiserPop
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! For every particle or hole count above a quarter of all modes, compare three successive canonical partition sums. -/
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
variable {P Q U : CM κ} [Fintype ι] {E : ι × Bool → CM κ}

variable [DecidableEq ι] [Nonempty ι] {J₀ : CM (Fock ι)}
  (hf : Fast J₀ basic K) (hc : ∀ j, Commute (pane ι j) J₀)
  (hn : 2 * ceiling K ^ 3 ≤ count ι)

def sector (H : CM (Fock ι)) (j : ℤ) := mass H (pane ι j)

include hf hc hn
theorem right (j : ℤ) (hj : count ι/4 ≤ (j:ℝ)) :
    sector J₀ j ^ 2 ≤ 64 * sector J₀ (j-1) * (sector J₀ (j+1) + sector J₀ j) := by
  refine three hf (gate (hc (j-1))) (gate (hc j)) (gate (hc (j+1)))
    (s:=false) ?_ (up j) hj (population ι j) hn
  simpa using up (ι:=ι) (j-1)

theorem left (j : ℤ) (hj : count ι/4 ≤ count ι - (j:ℝ)) :
    sector J₀ j ^ 2 ≤ 64 * sector J₀ (j+1) * (sector J₀ (j-1) + sector J₀ j) := by
  refine three hf (gate (hc (j+1))) (gate (hc j)) (gate (hc (j-1)))
    (s:=true) ?_ (down j) hj (holes ι j) hn
  simpa using down (ι:=ι) (j+1)

end Ladder
end Charge
end Plaquette
