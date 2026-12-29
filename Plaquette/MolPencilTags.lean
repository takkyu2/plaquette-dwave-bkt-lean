module

public import Plaquette.MolPencilReady
public import Plaquette.MolWireSix
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! On two distinct cells the gated exchange gives a product of the stated local events. -/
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

def onTag (h : Family M) (l : Levels) (v : V) (i : Tag J) (A : Note) :=
  (board (h.back v) l).full.op (tag i A.ink)

section
omit [Fintype V]
theorem gates_pair (h : Family M) (l : Levels) (hv : v ≠ u) :
    gates h l {v,u} = gate h l v * gate h l u := by
  rw [gates,(gates_sep h l _).insert_head (by simp [hv])]
  simp [pack]

theorem columns_cut (h : Family M) (l : Levels) (hv : v ≠ u)
    (i j : Tag J) (a b : Note) :
    piece (M v i) (M u j) l a.ink b.ink * gates h l {v,u} =
      onTag h l v i a * onTag h l u j b := by
  have hc : Commute (gate h l v) ((place (M u j) l).op b.ink) :=
    tint_comm ((gate_here h l (mem_singleton_self v)).pass
      (one_here h (mem_singleton_self u) j (column_even l b.ink)).away (by simp [hv]))
  rw [piece,gates_pair h l hv,onTag,onTag,Panel.one_tag,Panel.one_tag]
  rw [← Matrix.mul_assoc,Matrix.mul_assoc _ _ (gate h l v),← hc.eq,← Matrix.mul_assoc,Matrix.mul_assoc]
  rfl

theorem bed_cut (h : Family M) (l : Levels) (v u : V) (i j : Tag J) :
    bed2 (M v i) (M u j) l * gates h l {v,u} = gates h l {v,u} := by
  rw [bed2,Matrix.mul_assoc]
  have ha := unite h l (a:=(v,i)) (s:={v,u}) (by simp)
  have hb := unite h l (a:=(u,j)) (s:={v,u}) (by simp)
  exact (congrArg ((M v i).atSite (Mol.low l) * ·) hb).trans ha

end

end Wire

end Cellar
end Mol
end Plaquette
