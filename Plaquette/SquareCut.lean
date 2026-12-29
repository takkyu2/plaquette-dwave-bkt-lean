module

public import Plaquette.SquareAbsolute
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The microscopic spatial cut for each translated time source. -/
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


theorem route_eq (a : Fin n) (b : Cycle d) :
    routed a b (switch (M:=M) (N:=N)) = swing (cells a b) := by
  funext c i
  cases c <;> simp [swing,routed,switch]

variable (he : Even d) (hg : 0 < g) (ht : 80*N ≤ β)

include he hg ht in
theorem squareFrame (a : Fin n) (b : Cycle d) :
    Grove.Frame (thermal ((network hd hn).ham g) β) (code (N:=N) (positions n d M))
      (panel a b g β M N) (Mirror.parity (Mirror.Row d (Crystal.Slice a d × Tile M)))
      (lineSet a d M N) (routed a b switch) := by
  rw [route_eq]
  refine ⟨divides_index (divide_cells a b),wall_graded _ _ _ _ _,code_odd _,?_⟩
  let e := port (layout a (Tile M) b) (alternate d (stripe a (Tile M)))
  refine ⟨e.push,e.traceR,rate_network a b hd hn he hg ht,?_⟩
  intro c i
  obtain ⟨r,hr,hi⟩ := (positions_mounted a b M).track_code c i
  exact ⟨fun _ => r,hr,hi⟩

def cut (a : Fin n) (b : Cycle d) : Cut (thermal ((network hd hn).ham g) β)
    (reel N) (code (positions n d M)) switch (2/(80*g)) a b where
  K := Fock (Mirror.Row d (Crystal.Slice a d × Tile M))
  C := Lines (Crystal.Slice a d × Tile M)
  A := panel a b g β M N
  P := Mirror.parity _
  B := lineSet a d M N
  G := wire (seats a M) g
  frame := squareFrame hd hn he hg ht a b
  orth := wire_signals _ (seats_inj _) hg N
  sends := wire_coupled _ _ _ _ _ hg

end SquareBlock
end Surface
end Plaquette
