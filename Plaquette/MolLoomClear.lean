module

public import Plaquette.MolLoomUse
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The complemented hopping is entirely in the excited sector. Exact cancellation of like-pair commutators. -/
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

abbrev foot (e : Line V J κ) (M : V → Tag J → Rep κ) (l : Levels) :=
  bed2 (e.west M) (e.east M) l

theorem front (e : Line V J κ) (h : Family M) (l : Levels) :
    e.mask h l * e.foot M l = e.mask h l := by
  rw [mask,foot,bed2,← Matrix.mul_assoc,west,east,
    unite' h l (a:=e.start) e.ends_west,unite' h l (a:=e.finish) e.ends_east]

theorem back (e : Line V J κ) (h : Family M) (l : Levels) :
    e.foot M l * e.mask h l = e.mask h l := by
  rw [mask,foot,bed2,Matrix.mul_assoc,west,east,
    unite h l (a:=e.finish) e.ends_east,unite h l (a:=e.start) e.ends_west]

theorem Ready.front (he : e.Ready h l U d K L) :
    e.cut h l * tilt (e.east M) e.z (e.foot M l) = e.cut h l := by
  rw [foot,tilt_bed he.apart,cut,← map_mul,e.front]

theorem Ready.back (he : e.Ready h l U d K L) :
    tilt (e.east M) e.z (e.foot M l) * e.cut h l = e.cut h l := by
  rw [foot,tilt_bed he.apart,cut,← map_mul,e.back]

theorem Ready.clears (he : e.Ready h l U d K L) :
    let P := double κ (e.cut h l)
    let R := double κ (e.T M) - double κ (e.O M l)
    P * R = 0 ∧ R * P = 0 := by
  dsimp only
  rw [← map_sub,← map_mul,← map_mul]
  have ht : e.T M - e.O M l = e.power • tilt (e.east M) e.z
      (hop2 (e.west M) (e.east M) - crossing (e.west M) (e.east M) l) := by
    rw [T,O,map_sub,smul_sub]
  rw [ht,Matrix.mul_smul,Matrix.smul_mul]
  constructor
  · have hh := he.front
    rw [← hh,Matrix.mul_assoc (e.cut h l),← map_mul,foot,mul_sub,cut_first he.apart,
      sub_self,map_zero,mul_zero,smul_zero,map_zero]
  rw [← he.back,← Matrix.mul_assoc _ (tilt _ _ _) (e.cut h l),← map_mul,foot,sub_mul,
    first_cut he.apart,sub_self,map_zero,zero_mul,smul_zero,map_zero]

theorem Ready.attached (he : e.Ready h l U d K L) (hl : Matches l U d) :
    let P := e.cut h l
    P * bracket (e.Z M l U d) (e.Y M l) * P = P * e.change (M:=M) l U d * P := by
  dsimp only
  rw [Line.Z,Line.Y,bracket_scale,tilt_bracket,Line.change,sq,
    Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul]
  conv => lhs; arg 2; lhs; lhs; rw [← he.front]
  conv => lhs; arg 2; rhs; rw [← he.back]
  rw [Matrix.mul_assoc (e.cut h l),← Matrix.mul_assoc _ _ (e.cut h l),
    ← map_mul,Matrix.mul_assoc (e.cut h l) (tilt _ _ _),← map_mul,foot,second_lie he.apart hl,Matrix.mul_assoc]

theorem Ready.diag (he : e.Ready h l U d K L) (hl : Matches l U d) :
    let P := double κ (e.cut h l)
    P * (double κ e.surplus + lie (double κ (e.Z M l U d)) (double κ (e.Y M l))) * P = 0 := by
  dsimp only
  rw [← map_bracket,← map_add,← map_mul,← map_mul,mul_add,add_mul,he.attached hl,
    ← add_mul,← mul_add,he.correction,map_zero]

end Line

end Wire

end Cellar
end Mol
end Plaquette
