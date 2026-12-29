module

public import Plaquette.GraftChain
public import Plaquette.MolGraftExtract
public import Plaquette.RigRatio
public import Plaquette.MolRigRatio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Open-patch consistency for the four-site and seven-site repulsive Hubbard models. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Graft
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology Cellar Cellar.Wire Beads
open Harmonic Seed.Coat Arbor
open scoped Matrix.Norms.L2Operator Classical
variable {E D V W ι ρ κ ν J O : Type}

open Track
set_option synthInstance.maxSize 4096
variable {d n r m q : ℕ}

theorem square (hr : 2 ≤ r) (hm : 2*q+1 < m+1) (P : Cellar.Wire.Tuning) (f : ℕ → Copy m) :
    Consistent (Track.activity (n:=d) hr hm (fun _ => f) P)
      (Track.activity (n:=n) hr hm (fun _ => f) P) := by
  intro p j hj
  rw [Track.activity,Track.activity,Cellar.Wire.electronic,Cellar.Wire.electronic,
    roll,roll,strip,extend_spread p r j hj]
  exact Cellar.Wire.Growing.current _ (Track.physical d r m) (Track.physical n r m) P
    (offsets hm) f (route p hr) _

theorem molecule (hr : 2 ≤ r) (P : Mol.Cellar.Wire.Tuning) (f : ℕ → Copy m) :
    Consistent (Mol.Track.activity (n:=d) hr (fun _ => f) P)
      (Mol.Track.activity (n:=n) hr (fun _ => f) P) := by
  intro p j hj
  rw [Mol.Track.activity,Mol.Track.activity,Mol.Cellar.Wire.electronic,Mol.Cellar.Wire.electronic,
    roll,roll,strip,extend_spread p r j hj]
  exact Mol.Cellar.Wire.Growing.current _ (Mol.Track.physical d r m) (Mol.Track.physical n r m) P
    (Mol.Track.allShifts m) f (route p hr) _

end Graft
end Plaquette
