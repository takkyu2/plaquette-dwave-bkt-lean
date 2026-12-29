module

public import Plaquette.MolGraftSeat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A directed embedding of active edges preserves each normalized microscopic Laurent coefficient. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Plaquette.Cellar
open Plaquette.Cellar.Wire
namespace Cellar.Wire.Growing
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology Plaquette.Mol.Cellar.Duo Beads
open Harmonic Seed.Coat Arbor Plaquette.Graft
open scoped Matrix.Norms.L2Operator
set_option synthInstance.maxSize 4096
variable {E D V W ι ρ κ ν J O : Type}
  (v : V ↪ W) (B : Rig V J ι) (C : Rig W J ρ)

variable [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
  [DecidableEq V] [DecidableEq W] [Fintype J] [DecidableEq J]
  [Fintype O] [DecidableEq O] [DecidableEq E] [DecidableEq D]
  {G : RouteMap V E} {H : RouteMap W D} {p : E ↪ D}
  (P : Tuning) (S : Shifts J O)

omit [DecidableEq V] [DecidableEq W] [DecidableEq O] [DecidableEq E] [DecidableEq D] in
theorem base (p : E ↪ D) (Y : Finset V) (A : Finset E) :
    Lift.entry (modes v B C) (baseOp P B.toEmbedding S Y A) =
      baseOp P C.toEmbedding S (Y.map v) (A.map p) := by
  simp only [baseOp,map_add,map_smul,map_one,map_sum,sum_map,cell]

omit [DecidableEq E] [DecidableEq D] [DecidableEq O] in
theorem hop {A : Finset E} (h : Route G H v p A) (e : E) (he : e ∈ A) :
    Lift.entry (modes v B C) (currentOp P G S B.toEmbedding e) =
      currentOp P H S C.toEmbedding (p e) := by
  simp only [currentOp,h.src e he,h.dst e he,map_smul,map_sum,at_forward]

variable [Fintype E] [Fintype D]
omit [DecidableEq O] in
theorem current (f : ℕ → Tag J) {A : Finset E} (h : Route G H v p A) (j : Freq E) :
    extract P H S C.toEmbedding (fun _ => f) (A.map p) (insertFreq p j) =
      extract P G S B.toEmbedding (fun _ => f) A j := by
  apply Complex.ofReal_inj.mp
  refine extend_coeff p (extract_laurent P G S B.toEmbedding (fun _ => f) A)
    (extract_laurent P H S C.toEmbedding (fun _ => f) (A.map p)) ?_ j
  intro z
  rw [packed,packed,imageZ,imageZ,field_coeff,field_coeff,← source_tint,← source_tint,h.support]
  exact Plaquette.Graft.trace (Lift.entry (modes v B C)) p (Lift.entry_tr _)
    (base v B C P S p _ _) (source v B C P _ f) (hop v B C P S h) _ z

end Cellar.Wire.Growing
end Mol
end Plaquette
