module

public import Plaquette.MolPencilInner
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Both endpoints of the interpolation, before and after summing over a cell. -/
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

open Plaquette.Mol.Cellar.Wire.Line
variable [Fintype V]
variable {h : Family M} {G : E → Line V J κ}

variable {x y : Slot V J} {B H : CM κ} {R lam : ℝ} {i j : Tag J}

omit [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V] in
theorem pencil_one (M : V → Tag J → Rep κ) (x y : Slot V J) (a g : ℝ) (z : ℂ) (H B : CM κ) :
    (pencil x y a z 1 H B).total M g =
      g • (a • tilt (single M y) z (hop2 (single M x) (single M y))) + g^2 • (a^2 • H) := by
  simp only [Line.total,Line.T,Line.level,pencil,one_mul,one_pow,one_smul,Complex.coe_smul]
  module

omit [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V] in
theorem pencil_zero (M : V → Tag J → Rep κ) (x y : Slot V J) (a g : ℝ) (z : ℂ) (H B : CM κ) :
    (pencil x y a z 0 H B).total M g = g^2 • (a^2 • B) := by
  simp [Line.total,Line.T,Line.level,pencil]

def localH (h : Family M) (l : Levels) (U d γ g : ℝ) (v : V) (w : ℂ) :=
  tint κ (core (M v) l U d) + ∑ p, (internal h l U d γ v w p).total M g

omit [Fintype V] [DecidableEq V] in
theorem local_one (h : Family M) (l : Levels) (U d γ g : ℝ) (v : V) :
    localH h l U d γ g v 1 = tint κ (Intra.trueH (M v) l U d γ g) := by
  simp only [localH,internal,pencil_one,single,tilt,charged_zero,sq (Intra.unitJ J),Intra.unit_sq,
    sum_add_distrib,← smul_sum,Intra.trueH,Intra.T,Intra.V,Intra.port,map_add,map_sum,
    map_smul,add_assoc]

omit [Fintype V] [DecidableEq V] in
theorem local_zero [Nonempty J] (h : Family M) (l : Levels) (U d γ g β : ℝ) (v : V) :
    (-β) • localH h l U d γ g v 0 = tint κ (idle (M v) (h.back v) l U d β
      ((β*g^2)*(rates l).J) (rates l) γ) := by
  simp only [localH,internal,pencil_zero,sq (Intra.unitJ J),Intra.unit_sq,← smul_sum,
    Finset.sum_neg_distrib,idle,← scale_oven J _ _ _ (β*g^2),← turn_total,map_add,map_smul,map_sum]
  module

end Wire

end Cellar
end Mol
end Plaquette
