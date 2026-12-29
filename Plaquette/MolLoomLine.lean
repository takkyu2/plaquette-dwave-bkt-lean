module

public import Plaquette.MolLoomGap
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Interaction data on actual pairs of plates, before summation over a bounded-degree region. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Plaquette.Cellar
open Plaquette.Cellar.Wire

namespace Cellar
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology
open scoped Matrix.Norms.L2Operator
variable {ι κ α : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable {J : Type} [Fintype J] [DecidableEq J]
open scoped Kronecker

variable {l : Levels} {d U : ℝ}

variable {M : Tag J → Rep κ} {i j : Tag J} {A B : Op Orb} {X : Sq κ}

open Beads
variable {r t q γ w a b c u v s δ ε : ℝ} {p n : ℕ} {f : ℕ → Tag J}
  {D : Finset (Tag J)} {Y₁ Y₂ : Double J} {z : Seen (Tag J)}
  {E : Corner (Deck J) κ} {H : Sq κ}

variable {β g : ℝ}

namespace Wire
variable {D F : Rep κ} {z w' : ℂ} {C : CM κ}

open Plaquette.Mol.Cellar.Duo
variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
  {s t : Finset V} {v u : V} {M : V → Tag J → Rep κ}

open Beads.Region
variable {A : Finset V} {x y : E → Slot V J} {i j : E}
  {m : ℕ} {K L : ℝ}

structure Line (V J κ : Type) where
  start : Slot V J
  finish : Slot V J
  z : ℂ
  power : ℂ
  ideal : CM κ
  surplus : CM κ

namespace Line
variable (e : Line V J κ) (M : V → Tag J → Rep κ)
def ends := ({e.start.1,e.finish.1} : Finset V)
def plates := ({e.start,e.finish} : Finset (Slot V J))
abbrev west := single M e.start
abbrev east := single M e.finish
def Z (l : Levels) (U d : ℝ) := e.power • tilt (e.east M) e.z (rotor (e.west M) (e.east M) l U d)
def T := e.power • tilt (e.east M) e.z (hop2 (e.west M) (e.east M))
def O (l : Levels) := e.power • tilt (e.east M) e.z (crossing (e.west M) (e.east M) l)
def Y (l : Levels) := e.power • tilt (e.east M) e.z (midway (e.west M) (e.east M) l)
def level := e.ideal + e.surplus
def total (g : ℝ) := g • e.T M + g^2 • e.level

variable {M}
def mask (h : Family M) (l : Levels) := gates h l e.ends
def cut (h : Family M) (l : Levels) := tint κ (e.mask h l)
def change (l : Levels) (U d : ℝ) := e.power^2 • tilt (e.east M) e.z
    (link (e.west M) (e.east M) l U d)

structure Ready (e : Line V J κ) (h : Family M) (l : Levels) (U d K L : ℝ) : Prop where
  diff : e.start ≠ e.finish
  strip : |e.z.re| ≤ 2
  short : ‖e.power‖ ≤ K
  low : ‖e.ideal‖ ≤ L
  high : ‖e.surplus‖ ≤ K
  region : Here M e.ends e.level
  correction : e.cut h l * (e.surplus + e.change (M:=M) l U d) * e.cut h l = 0

variable {h : Family M} {e f : Line V J κ}
theorem Ready.apart (he : e.Ready h l U d K L) : Apart (e.west M) (e.east M) := h he.diff

omit [DecidableEq J] [Fintype J] [Fintype κ] [DecidableEq κ] in
theorem ends_west (e : Line V J κ) : e.start.1 ∈ e.ends := by simp [ends]
omit [DecidableEq J] [Fintype J] [Fintype κ] [DecidableEq κ] in
theorem ends_east (e : Line V J κ) : e.finish.1 ∈ e.ends := by simp [ends]

omit [Fintype J] [DecidableEq J] [DecidableEq V] in
theorem Y_eq (M : V → Tag J → Rep κ) (l : Levels) (e : Line V J κ) :
    double κ (e.Y M l) = double κ (e.T M) - (1/2:ℝ) • double κ (e.O M l) := by
  rw [Y,midway,map_sub,map_smul (tilt _ _),smul_sub,smul_comm e.power,map_sub,map_smul (double κ) (1/2:ℝ),T,O]

end Line

end Wire

end Cellar
end Mol
end Plaquette
