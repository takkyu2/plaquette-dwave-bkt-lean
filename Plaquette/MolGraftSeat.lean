module

public import Plaquette.GraftRoute
public import Plaquette.MolTrackRigid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Insert unchanged cells, plates, and directed hopping terms into the larger Fock space. -/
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

def modes : ι ↪ ρ := B.symm.toEmbedding.trans ((link v).trans C.toEmbedding)
theorem modes_at (x : V) (i : Tag J × Orb) :
    modes v B C (B (x,i)) = C (v x,i) := by
  simp [modes]
  rfl

variable [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
  [DecidableEq V] [DecidableEq W] [Fintype J] [DecidableEq J]

omit [DecidableEq V] [DecidableEq W] in
theorem cell (x : V) (Y : Sq (Room J)) :
    Lift.entry (modes v B C) (embedCell B.toEmbedding x Y) =
      embedCell C.toEmbedding (v x) Y := by
  have h : (Lift.entry (modes v B C)).comp (embedCell B.toEmbedding x) =
      embedCell C.toEmbedding (v x) := by
    apply fock_ext order
    · intro i
      rw [AlgHom.comp_apply,embedCell,embedCell,Lift.entry_up,Lift.entry_up,Lift.entry_up]
      exact congrArg (create order) (modes_at v B C x i)
    intro i
    rw [AlgHom.comp_apply,embedCell,embedCell,Lift.entry_tr,Lift.entry_tr,Lift.entry_up,
      Lift.entry_up,Lift.entry_tr,Lift.entry_up]
    exact congrArg (fun y => (create order y)ᵀ) (modes_at v B C x i)
  exact DFunLike.congr_fun h Y

omit [DecidableEq V] [DecidableEq W] in
theorem at_plate (x : V) (i : Tag J) (Y : Op Orb) :
    Lift.entry (modes v B C) ((plate B.toEmbedding x i).atSite Y) =
      (plate C.toEmbedding (v x) i).atSite Y := by
  rw [← insert_plate,cell,insert_plate]

omit [DecidableEq V] [DecidableEq W] in
theorem at_forward (x y : V) (i j : Tag J) :
    Lift.entry (modes v B C) (forward (plate B.toEmbedding x i) (plate B.toEmbedding y j)) =
      forward (plate C.toEmbedding (v x) i) (plate C.toEmbedding (v y) j) := by
  simp only [forward,shaft,map_sum,map_smul,map_mul,at_plate]
  rfl

theorem source (P : Tuning) (A : Finset V) (f : ℕ → Tag J) :
    Lift.entry (modes v B C) (sourceBlock P B.toEmbedding (fun _ => f) A) =
      sourceBlock P C.toEmbedding (fun _ => f) (A.map v) := by
  rw [source_real,source_real,map_smul,card_map]
  refine congrArg (_ • ·) (mapped_pack _ A
    (together_fixed P _ (fun _ => f)).sep (together_fixed P _ (fun _ => f)).sep ?_)
  intro x
  rw [together,← embed_insert,cell,embed_insert]
  rfl

end Cellar.Wire.Growing
end Mol
end Plaquette
