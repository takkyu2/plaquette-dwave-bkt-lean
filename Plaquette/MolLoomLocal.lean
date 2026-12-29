module

public import Plaquette.MolLoomUse
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The complex generator and both hopping combinations are supported at the two end vertices. -/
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

variable {M : Tag J → Rep κ} {i j : Tag J} {A B : Op Orb} {X Y : Sq κ}

open Beads
variable {r t q γ w a b c u v s δ ε : ℝ} {p n : ℕ} {f : ℕ → Tag J}
  {D : Finset (Tag J)} {Y₁ Y₂ : Double J} {z : Seen (Tag J)}
  {E : Corner (Deck J) κ} {H : Sq κ}

variable {β g : ℝ}

namespace Wire
variable {D F : Rep κ} {z w' : ℂ} {C Z : CM κ}

open Plaquette.Mol.Cellar.Duo
variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
  {s t : Finset V} {v u : V} {M : V → Tag J → Rep κ}

open Beads.Region
variable {A : Finset V} {x y : E → Slot V J} {i j : E}
  {m : ℕ} {K L : ℝ}

namespace Line
variable {h : Family M} {e f : Line V J κ}

theorem Ready.z_here (he : e.Ready h l U d K L) (hl : Matches l U d) :
    Here M e.ends (e.Z M l U d) where
  away v hv i := by
    apply he.Z_other hl (u:=(v,i))
    · intro hh
      exact hv (by rw [show v = e.start.1 from congrArg Prod.fst hh]; exact e.ends_west)
    intro hh
    exact hv (by rw [show v = e.finish.1 from congrArg Prod.fst hh]; exact e.ends_east)
  made Y hy := (keeps_rotor (hy _ e.ends_west e.start.2) (hy _ e.ends_east e.finish.2)
    _ _ _ _).smul_left _

theorem Ready.y_here (he : e.Ready h l U d K L) : Here M e.ends (e.Y M l) where
  away v hv i := by
    apply he.Y_other (u:=(v,i))
    · intro hh
      exact hv (by rw [show v = e.start.1 from congrArg Prod.fst hh]; exact e.ends_west)
    intro hh
    exact hv (by rw [show v = e.finish.1 from congrArg Prod.fst hh]; exact e.ends_east)
  made Y hy := (keeps_midway (hy _ e.ends_west e.start.2) (hy _ e.ends_east e.finish.2)
    _ _).smul_left _

omit [Fintype J] [DecidableEq J] in
theorem t_here (e : Line V J κ) (h : Family M) : Here M e.ends (e.T M) :=
  (tilted_here h e.ends_west e.ends_east _ _ _).scale _

theorem Ready.whole (he : e.Ready h l U d K L) (g : ℝ) : Here M e.ends (e.total M g) :=
  ((e.t_here h).scale _).add (he.region.scale _)

theorem Ready.detached (he : e.Ready h l U d K L) (hl : Matches l U d)
    (hy : Here M s C) (hd : Disjoint e.ends s) :
    Commute (double κ (e.Z M l U d)) (double κ C) :=
  ((he.z_here hl).pass hy.away hd).map (double κ)

end Line

end Wire

end Cellar
end Mol
end Plaquette
