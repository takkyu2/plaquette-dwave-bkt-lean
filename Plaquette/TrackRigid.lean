module

public import Plaquette.TrackSwap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The interaction coefficients inherit every symmetry required by the initial comparison. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Track
open Cellar Wire Square Beads Harmonic
variable {n r m q : ℕ} {a b : Bool} {x y : Site n} {i j : Fin (r+1)}

variable {e f : Bond n} {p t : Leg n r} {u v : Point n r}

variable (hr : 2 ≤ r) {w : Freq (Leg n r)} {z : Current n}

open Coarse Seed.Pool Seed.Coat Polymer
variable {π₀ : Picture n}

namespace Primal
variable (T : Primal π₀)

open Matrix Plaquette.Lattice Crown Tensor
variable {ρ : Type} [Fintype ρ] [DecidableEq ρ] (hm : 2*q+1 < m+1)
  (B₀ : Rig (Point n r) (Track.Label m) ρ) (P : Tuning)

open LineSeries
variable (f₀ : ℕ → Tag (Track.Label m))
theorem extract_pass (D : Finset (Leg n r)) (j : Freq (Leg n r)) :
    Wire.extract P (layout n hr) (offsets hm) B₀.toEmbedding (fun _ => f₀)
        ((T.path r).finsetCongr D) (paint (T.path r) (fun p => T.time ^^ T.rev p.1) ℤ j) =
      Wire.extract P (layout n hr) (offsets hm) B₀.toEmbedding (fun _ => f₀) D j := by
  rw [Wire.extract,Wire.extract,T.pass_support hr,
    show ((T.path r).finsetCongr D).card = D.card from card_map _]
  apply congrArg (· * _)
  exact transported (T.path r) (fun p => T.rev p.1) (swapBasis B₀ (T.vertex r)) T.time
    (perm_base B₀ (T.vertex r) P _ (T.path r) _ _)
    (perm_source B₀ (T.vertex r) P _ f₀)
    (T.change_current hr hm B₀ P) (base_symmetric ..) (source_symmetric ..) D j

theorem spread_move (r : ℕ) (j : Current n) :
    spread (Fin (r+1)) (rotate π₀ j) =
      paint (T.path r) (fun p => T.time ^^ T.rev p.1) ℤ (spread (Fin (r+1)) j) := by
  funext p
  obtain ⟨e,rfl⟩ := (T.path r).surjective p
  rw [paint_at]
  change rotate π₀ j (onBond π₀ e.1) = _
  rw [rotate_at,T.sign];rfl

include T in
theorem rigid : Cable.Rigid
    (Wire.electronic P (layout n hr) (offsets hm) B₀.toEmbedding (fun _ => f₀)) π₀ := by
  intro A j _
  rw [Wire.electronic,Beads.roll,T.pass_strip,T.spread_move]
  exact T.extract_pass hr hm B₀ P f₀ _ _

theorem symmetric : Cable.Symmetric
    (Wire.electronic P (layout n hr) (offsets hm) B₀.toEmbedding (fun _ => f₀)) :=
  ⟨fun x => (transport x).rigid hr hm B₀ P f₀,(Track.diagonal n).rigid hr hm B₀ P f₀,
    (reflected n).rigid hr hm B₀ P f₀,(backward n).rigid hr hm B₀ P f₀⟩

end Primal

end Track
end Plaquette
