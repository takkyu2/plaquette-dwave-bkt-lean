module

public import Plaquette.MolChairPass
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The physical source, the spin block, and the free generator pass through the inclusion. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Plaquette.Cellar
open Plaquette.Cellar.Wire

namespace Cellar.Wire
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology Plaquette.Mol.Cellar.Duo Beads
open scoped Matrix.Norms.L2Operator
variable {V E O J κ : Type} [DecidableEq V] [DecidableEq E] [DecidableEq O] [DecidableEq J]
  [Fintype J] [Fintype κ] [DecidableEq κ]
  {l : Levels} {d U γ β g r a b lam R : ℝ} {M : V → Tag J → Rep κ} {h : Family M}
  {A T : Finset V} {D I : Finset E} {v u : V} {e f : E} {z : E → ℂ} {w : V → ℂ}

variable {ι ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
open Matrix

variable (L : Seating V J ρ) (v : V)
omit [DecidableEq V]

theorem embed_stack (W : ℕ → Sq (Room J)) (n : ℕ) :
    embedCell L v (stack W n) = stack (fun i => embedCell L v (W i)) n := by
  induction n with
  | zero => simp [stack]
  | succ n ih => rw [stack,map_mul,ih,stack]

theorem embed_insert (p : ℕ) (l : Levels) (r : ℝ) (f : ℕ → Tag J) :
    embedCell L v (insertD p l r (chair J) f) = insertD p l r (plate L v) f := by
  simp only [insertD,bouquet,ribbon,map_sum,map_smul,embed_stack,sourceAt,insert_plate]

theorem embed_board (l : Levels) (Y : Double J) :
    embedCell L v ((board (chair_ok J) l).full.op Y) =
      (board ((seated L).back v) l).full.op Y := by
  change embedCell L v ((board (chair_ok J) l).table.extend Y) =
      (board ((seated L).back v) l).table.extend Y
  simp only [Units.formula,map_sum,map_smul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => congrArg (_ • ·) ?_
  change embedCell L v ((board (chair_ok J) l).array (Panel.token i j)) =
      (board ((seated L).back v) l).array (Panel.token i j)
  rw [Panel.array,pack_map,Panel.array]
  exact pack_congr fun _ _ => insert_plate ..

theorem embed_idle (l : Levels) (U d β a : ℝ) (b : Twins.Mix) (γ : ℝ) :
    embedCell L v (idle (chair J) (chair_ok J) l U d β a b γ) =
      idle (plate L v) ((seated L).back v) l U d β a b γ := by
  simp only [idle,core,map_add,map_sum,map_smul,embed_board,insert_plate]

theorem embed_event (l : Levels) (r γ : ℝ) (i : Tag J) (a : Note) (on : Bool) :
    embedCell L v (event (board (chair_ok J) l).full r γ i a on) =
      event (board ((seated L).back v) l).full r γ i a on := by
  cases on <;> simp [event,embed_board]

end Cellar.Wire
end Mol
end Plaquette
