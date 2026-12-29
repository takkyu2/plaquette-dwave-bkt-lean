module

public import Plaquette.MolCellColumn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Dimension of the simultaneous low subspace and the induced trace. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Plaquette.Cellar

namespace Cellar
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology
open scoped Matrix.Norms.L2Operator
variable {ι κ α : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable {J : Type} [Fintype J] [DecidableEq J]
open scoped Kronecker

variable {l : Levels} {d U : ℝ}

variable {M : Tag J → Rep κ} {i j : Tag J} {A B : Op Orb} {X Y : Sq κ}

def Size (J κ : Type) [Fintype J] [Fintype κ] :=
  Fintype.card κ = (Fintype.card (Fock Orb)) ^ Fintype.card (Tag J)

theorem deck_size (J : Type) [Fintype J] [DecidableEq J] : Fintype.card (Deck J) = 2^Fintype.card (Tag J) := by
  simp [Deck,Config,Tag,two_mul,pow_add]

theorem panel_size (hb : Back M) (hs : Size J κ) (l : Levels) :
    (board hb l).full.P.trace = Fintype.card (Deck J) := by
  rw [Panel.full_P]
  have he : (board hb l).gate = fun i => (M i).atSite (low l) := funext (gate_at hb l)
  rw [he]
  have hh := traced_pack (D:=univ) (E:=fun i => (M i).atSite)
    (X:=fun _ => low l) (Z:=1) (fun _ _ _ _ h => (hb h).right
      ((low_even l).trans (even_low l).symm)) (fun _ _ _ => Commute.one_left _)
  rw [mul_one,prod_const,card_univ,ground_trace,Matrix.trace_one] at hh
  rw [hh,deck_size,show Fintype.card κ = _ from hs]
  push_cast
  rw [div_pow,div_mul_cancel₀ _ (by positivity)]

theorem trace_board (hb : Back M) (hs : Size J κ) (l : Levels) (X : Double J) :
    ((board hb l).full.op X).trace = X.trace :=
  Corner.preserves _ (panel_size hb hs l) X

theorem full_gate (hb : Back M) (l : Levels) (i : Tag J) :
    (M i).atSite (low l) * (board hb l).full.P = (board hb l).full.P := by
  rw [Panel.full_P,← gate_at hb l,((board hb l).gate_sep univ).left (mem_univ i),
    ← Matrix.mul_assoc]
  have hp : Projection ((board hb l).gate i) := (board hb l).cell i |>.proj
  rw [hp.idem]

theorem gate_pass (hb : Back M) (l : Levels) (i : Tag J) :
    (board hb l).full.P * (M i).atSite (low l) = (board hb l).full.P := by
  have ht := congrArg Matrix.transpose (full_gate hb l i)
  rwa [transpose_mul,(board hb l).full.proj.symm.eq,← (M i).tr,(low_proj l).symm.eq] at ht

end Cellar
end Mol
end Plaquette
