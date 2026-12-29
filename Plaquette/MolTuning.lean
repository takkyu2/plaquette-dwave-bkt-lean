module

public import Plaquette.MolChairJoin
public import Plaquette.MolIntraValid
public import Plaquette.FlightBill
public import Plaquette.MolWireFee
public import Plaquette.GateControl
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The physical parameters and finite cutoffs used in the marked-cell estimate. -/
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
  {l : Levels} {d U γ β g r a lam R : ℝ} {M : V → Tag J → Rep κ} {h : Family M}
  {A T : Finset V} {D I : Finset E} {v u : V} {e f : E} {z : E → ℂ} {w : V → ℂ}

variable {ι ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
open Matrix

variable {L : Seating V J ρ} {X W : V → Sq (Room J)} {Y Z : CM (Fock ρ)}

structure Tuning where
  l : Levels
  U : ℝ
  d : ℝ
  γ : ℝ
  lam : ℝ
  β : ℝ
  g : ℝ
  r : ℝ
  p : ℕ
  cap : ℝ

namespace Tuning
variable (P : Tuning)
def b := P.β*P.g^2
def jxy := P.b * (rates P.l).J
def jz := rates P.l
def linkX (O : Type) [Fintype O] := Fintype.card O * (P.b*P.lam^2) *
  ((rates P.l).J * P.r^2)
def gas (J : Type) [Fintype J] [DecidableEq J] := Twins.oven J P.jxy P.jz P.γ

def sourceD (f : ℕ → Tag J) := insertD P.p P.l P.r (chair J) f
def trueCell (J : Type) [Fintype J] [DecidableEq J] :=
  Intra.exact (chair J) P.l P.U P.d P.γ P.g P.β
def singleZ (J : Type) [Fintype J] [DecidableEq J] := (exp (P.trueCell J)).trace
def normalize (J : Type) [Fintype J] [DecidableEq J] := Fintype.card (Room J) / P.singleZ J
def startD (f : ℕ → Tag J) := P.normalize J • P.sourceD f
def freeCell (J : Type) [Fintype J] [DecidableEq J] :=
  idle (chair J) (chair_ok J) P.l P.U P.d P.β P.jxy P.jz P.γ
def moveCell (i : Tag J) (a : Note) (on : Bool) :=
  event (board (chair_ok J) P.l).full P.r P.γ i a on

theorem singleZ_pos (J : Type) [Fintype J] [DecidableEq J] : 0 < P.singleZ J :=
  Intra.weight_pos (chair_ok J) ..

theorem normalize_pos (J : Type) [Fintype J] [DecidableEq J] : 0 < P.normalize J :=
  div_pos (by positivity) (P.singleZ_pos J)

end Tuning

structure Regular (P : Tuning) (J O : Type) [Fintype J] [DecidableEq J] [Fintype O]
    (δ R w : ℝ) : Prop where
  matchL : Matches P.l P.U P.d
  setting : Twins.Range P.jxy P.jz w P.r P.γ
  lam : |P.lam| ≤ 2
  cost : Fintype.card O * P.lam^2 ≤ P.cap
  positive : 0 ≤ P.g
  temp : 0 ≤ P.β
  lower : 1 ≤ P.b
  upper : P.b ≤ 2
  cutoff : P.g ≤ Intra.cutoff J δ
  polydisk : P.g ≤ radius J O R
  wide : 1 ≤ R
  length : 1 ≤ P.p
  many : Rates (Tag J) P.p δ (boxFee^256)
  accurate : Accurate J P.p δ

end Cellar.Wire
end Mol
end Plaquette
