module

public import Plaquette.MolPencilReady
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Intra-cell interpolation with the original detuning and no vertical magnetic field. -/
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

omit [Fintype V] [DecidableEq V] in
theorem gates_one (h : Family M) (l : Levels) (v : V) : gates h l {v} = gate h l v := by
  simp [gates,pack]

def internal (h : Family M) (l : Levels) (U d γ : ℝ) (v : V) (w : ℂ) (p : Edge J) :=
  pencil (v,Intra.left p) (v,Intra.right p) (Intra.unitJ J) 0 w
    (tint κ (Intra.extra (M v) l U d γ p))
    (-tint κ ((board (h.back v) l).full.op
      (turn (Intra.left p) (Intra.right p) (rates l).J (rates l) γ)))

omit [Fintype V] in
theorem internal_ok [Nonempty κ] [Nonempty J] (h : Family M) (hl : Matches l U d)
    (hγ : |γ| ≤ 201/500) (hw : ‖w'‖ ≤ R^2) (v : V) (p : Edge J) :
    (internal h l U d γ v w' p).Ready h l U d (highRate R) flat := by
  refine pencil_ready hl (by simp [Intra.distinct p])
    ((Intra.unit_cost J).trans (by norm_num)) (by norm_num) hw ?_ ?_ ?_ ?_
  · exact tax_here h (by simp) (by simp) _ _ _ _ _ _
  · rw [← neg_one_smul ℝ]
    exact (full_here h (by simp) l _).scale _
  · exact ((tint_short _).trans (tax_cost J hl hγ _ _)).trans (le_add_of_nonneg_right (by norm_num))
  simp only [single,Intra.extra,insert_eq_of_mem (mem_singleton_self v),
    gates_one,gate,tilt,charged_zero,← map_add,← map_mul,inner_cut,map_neg]

end Wire

end Cellar
end Mol
end Plaquette
