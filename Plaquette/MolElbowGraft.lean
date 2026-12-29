module

public import Plaquette.MolGraftExtract
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Insert position-dependent copy labels along a directed patch embedding. -/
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

theorem stream_source (P : Tuning) (A : Finset V) (F : V → ℕ → Tag J) (R : W → ℕ → Tag J)
    (hr : ∀ x, R (v x) = F x) :
    Lift.entry (modes v B C) (sourceBlock P B.toEmbedding F A) =
      sourceBlock P C.toEmbedding R (A.map v) := by
  rw [source_real,source_real,map_smul,card_map]
  refine congrArg (_ • ·) (mapped_pack _ A
    (together_fixed P _ F).sep (together_fixed P _ R).sep ?_)
  intro x
  rw [together,← embed_insert,cell,embed_insert,together,hr]

variable [Fintype E] [Fintype D]
omit [DecidableEq O] in
theorem stream_current (F : V → ℕ → Tag J) (R : W → ℕ → Tag J) (hr : ∀ x, R (v x) = F x)
    {A : Finset E} (h : Route G H v p A) (j : Freq E) :
    extract P H S C.toEmbedding R (A.map p) (insertFreq p j) =
      extract P G S B.toEmbedding F A j := by
  apply Complex.ofReal_inj.mp
  refine extend_coeff p (extract_laurent P G S B.toEmbedding F A)
    (extract_laurent P H S C.toEmbedding R (A.map p)) ?_ j
  intro z
  rw [packed,packed,imageZ,imageZ,field_coeff,field_coeff,← source_tint,← source_tint,h.support]
  exact Plaquette.Graft.trace (Lift.entry (modes v B C)) p (Lift.entry_tr _)
    (base v B C P S p _ _) (stream_source v B C P _ F R hr) (hop v B C P S h) _ z

end Cellar.Wire.Growing
end Mol
end Plaquette
