module

public import Plaquette.SquareCharge
public import Plaquette.TideVacuum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The normalized physical twist is the phase of the near seam. -/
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

open Crystal.Layer Crystal.Canopy Phase
variable (hd : 0 < d) (hn : M + 2*n ≤ 70)

variable (he : Even d) (hg : 0 < g) (ht : 80*N ≤ β)

theorem twist (a : Fin n) (b : Cycle d) :
    Rose.Twisted (cut hd hn he hg ht a b) (dial hd hn he hg ht a b)
      (thermalZ hd hn g β) (Crystal.Z (squares M tuned g) g β a b) := by
  intro t
  have hx := (panel_limit a b he hg ht M (displacement n d M) t).div_const
    (thermalZ hd hn g β)
  have heq : Real.exp (-β*displacement n d M) * (Crystal.Z (squares M tuned g) g β a b t).re /
      thermalZ hd hn g β =
      (Crystal.Z (squares M tuned g) g β a b t).re / (Crystal.Z (squares M tuned g) g β a b 0).re := by
    rw [displaced a b hd hn he hg ht,mul_div_mul_left _ _ (Real.exp_pos _).ne']
  rw [heq] at hx
  simp only [Rose.start,Tide.vacuum]
  exact hx

end SquareBlock
end Surface
end Plaquette
