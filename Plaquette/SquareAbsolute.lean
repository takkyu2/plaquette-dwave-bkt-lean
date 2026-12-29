module

public import Plaquette.TideAbsolute
public import Plaquette.SquareUnscaled
public import Plaquette.CascadeCost
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Absolute bound for all subsets of electronic pair tags on the square clock. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Surface
open Matrix Tensor Mirror Filter Topology NormedSpace
open scoped Kronecker Matrix.Norms.Operator
namespace SquareBlock
open Crystal Local Plaquette.Lattice
set_option synthInstance.maxSize 4096
variable {n d M m R N : ℕ} {g β : ℝ} {X ι : Type} [Fintype X] [DecidableEq X]
    [Fintype ι] [DecidableEq ι]

open Crystal.Layer Crystal.Canopy
variable (hd : 0 < d) (hn : 64 + 2*n ≤ 70)

theorem absolute (g : ℝ) (hβ : 80*N ≤ β) :
    Absolute (thermal ((network hd hn).ham g) β) (reel N) (code (positions n d 64))
      (2^2) (thermalZ hd hn g β) := by
  have hc (y : Grid n d) (i : Fin 64) : calibrated (pinpoint (positions n d 64 y i)) := by
    rw [positions_channels hd hn (y,i)]
    exact (network hd hn).calibrated_site _
  apply Tide.absolute (thermalZ_pos hd hn g β)
  intro Y _ _ u o
  exact tag_trace ((network hd hn).ham_sym g) o hβ
    (fun i => tag_code _ hc (u i).1 (u i).2)

end SquareBlock
end Surface
end Plaquette
