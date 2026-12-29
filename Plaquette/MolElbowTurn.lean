module

public import Plaquette.MolTrackRigid
public import Plaquette.MolElbowSwap
public import Plaquette.ElbowTape
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Symmetries preserve the electronic activity with both copy labels transported. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Plaquette.Cellar

namespace Track
open Plaquette.Track Plaquette.Mol.Cellar Plaquette.Mol.Cellar.Wire Square Beads Harmonic
open Plaquette.Cellar.Wire (RouteMap)
variable {n r m q : ℕ} {a b : Bool} {x y : Site n} {i j : Fin (r+1)}

variable {e f : Bond n} {p t : Leg n r} {u v : Point n r}

variable (hr : 2 ≤ r) {w : Freq (Leg n r)} {z : Current n}

open Coarse Seed.Pool Seed.Coat Polymer
variable {π₀ : Picture n}

namespace Primal
variable (T : Primal π₀)

open Matrix Plaquette.Lattice Crown Tensor
variable {ρ : Type} [Fintype ρ] [DecidableEq ρ]
  (B₀ : Rig (Point n r) (Plaquette.Track.Label m) ρ) (P : Tuning)

open LineSeries
theorem extract_stream (F R : Point n r → ℕ → Tag (Plaquette.Track.Label m))
    (he : ∀ v, R (T.vertex r v) = F v) (D : Finset (Leg n r)) (j : Freq (Leg n r)) :
    Mol.Cellar.Wire.extract P (layout n hr) (allShifts m) B₀.toEmbedding R
        ((T.path r).finsetCongr D) (paint (T.path r) (fun p => T.time ^^ T.rev p.1) ℤ j) =
      Mol.Cellar.Wire.extract P (layout n hr) (allShifts m) B₀.toEmbedding F D j := by
  rw [Mol.Cellar.Wire.extract,Mol.Cellar.Wire.extract,T.pass_support hr,
    show ((T.path r).finsetCongr D).card = D.card from card_map _]
  apply congrArg (· * _)
  exact transported (T.path r) (fun p => T.rev p.1) (swapBasis B₀ (T.vertex r)) T.time
    (perm_base B₀ (T.vertex r) P _ (T.path r) _ _)
    (pass_stream B₀ (T.vertex r) P _ F R he)
    (T.change_current hr B₀ P) (base_symmetric ..) (source_symmetric ..) D j

open Elbow
set_option synthInstance.maxSize 4096

theorem spin_tape (f g : ℕ → Copy m) (X : Finset (Site n)) (v : Point n r) :
    tape r f g (X.image T.move) (T.vertex r v) = tape r f g X v := by
  change tape r f g _ (T.points r v) = _
  rcases point_cases v with ⟨x,rfl⟩|⟨e,k,rfl⟩
  · rw [T.at_joint,tape_joint,tape_joint]
    simp
  rw [T.at_middle,tape_mid,tape_mid]

theorem turn_tape (f g : ℕ → Copy m) (X : Finset (Site n)) (A : Part n) (j : Current n) :
    Mol.Cellar.Wire.electronic P (layout n hr) (allShifts m) B₀.toEmbedding
      (tape r f g (X.image T.move)) (carry π₀ A) (rotate π₀ j) =
    Mol.Cellar.Wire.electronic P (layout n hr) (allShifts m) B₀.toEmbedding
      (tape r f g X) A j := by
  simp only [Mol.Cellar.Wire.electronic,Beads.roll,T.pass_strip,T.spread_move]
  exact T.extract_stream hr B₀ P _ _ (T.spin_tape f g X) _ _

end Primal

end Track
end Mol
end Plaquette
