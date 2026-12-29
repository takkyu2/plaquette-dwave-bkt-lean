module

public import Plaquette.MolRainLayer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The unmarked Gibbs trace on every short even winding. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Mol
open scoped Plaquette.Seven

namespace Track
open Plaquette.Track Plaquette.Mol.Cellar Plaquette.Mol.Cellar.Wire Beads Harmonic
open Plaquette.Cellar.Wire (RouteMap tint)
open Molecule (Atom viaF endpt M corner)
variable {n r m : ℕ} {a b : Bool} {x y : Site n} {i j : Fin (r+1)}

variable {e f : Bond n} {p t : Leg n r} {u v : Point n r}

variable (hr : 2 ≤ r) {w : Freq (Leg n r)} {z : Current n}

open Matrix Tensor Plaquette.Lattice Crown
set_option synthInstance.maxSize 4096
variable (P : Tuning) {g C U d μ : ℝ} {i₀ j₀ : Copy m}

variable {δ R₀ σ ε X₀ a₀ : ℝ} {P : Tuning}
  (hP : Regular P (Plaquette.Track.Label m) (Copy m) δ R₀ σ)
  (F : Point n r → ℕ → Copy m)

open Filter Topology Coarse.Choices Seed.Coat Veil
variable {c γ β l₀ : ℝ} {l : Levels}

open Flux
variable {B : Provision c r m} (h : Window P B σ)

open Plaquette.Mol.Cellar.Wire.Vapor
open Plaquette.Cellar.Wire.Vapor (scalar)
namespace Rain
variable {s o d₀ K L M α δ₀ v₀ ε₀ : ℝ}

variable (Z : Zone P B σ δ₀ K M L) (hs : |s-P.γ| < δ₀)

open Test Coarse Coarse.Background
variable {u₀ : Winding} (htop : Stage n (Track.width P c)) (hu : Horizon.near n (twice u₀))

namespace Zone

def modelLine (Z : Zone P B σ δ₀ K M L) (F : Point n r → ℕ → Copy m) (s t : ℝ) :=
  Cable.coat (Track.width P c) (activity Z.valid.length F (vary P σ (s+t)))

include hs in
theorem unmarked {U : ℂ → Seed.Coat.Part n → Current n → ℂ}
    (ha : Mist.Line L (Track.width P c) (Z.modelLine F s) U)
    (t : ℝ) (ht : |t| < L) (w : Winding) :
    cut (vary P σ (s+t)) c (1:InsertOp n r m) (twice w) =
        common Z.valid.length (vary P σ (s+t)) n m *
          exactSum (Track.width P c) (packet (Z.modelLine F s t)) 0 0 w := by
  have h' := (Z.within hs (ht.trans Z.half.2.1)).1
  have hh : Odd.Draw (Track.width P c) (common Z.valid.length (vary P σ (s+t)) n m)
      0 0 (Z.modelLine F s t) (loops (hub (vary P σ (s+t)) r m c) none P.β) :=
    Cable.draws _ _ (fun _ hj => target_loop h'.length h'.ok F h'.cheap.fixed hj)
  exact Seam.draw_cut hh Z.valid.rate (ha.real ht) (Seam.unit_source (hub (vary P σ (s+t)) r m c) n P.β) w

theorem center_eq {U : ℂ → Seed.Coat.Part n → Current n → ℂ}
    (hs : |s-P.γ| < δ₀) (ha : Mist.Line L (Track.width P c) (Z.modelLine F s) U)
    (t : ℝ) (ht : |t| < L) :
    cut (vary P σ (s+t)) c (1:InsertOp n r m) 0 =
        common Z.valid.length (vary P σ (s+t)) n m *
          exactSum (Track.width P c) (packet (Z.modelLine F s t)) 0 0 0 := by
  simpa only [show twice 0=0 by ext;simp [twice]] using Z.unmarked F hs ha t ht 0

include Z hs htop hu in
theorem loop :
    AnalyticPair P c σ s K (Sky.window n (Track.width P c) L) (1:InsertOp n r m) (twice u₀) := by
  obtain ⟨f,_,hf⟩ := Crown.reserve (J:=Label m) (false,0) (enough_labels Z.valid.ok)
  let A : Point n r → ℕ → Copy m := fun _ => f
  obtain ⟨U,hA⟩ := Z.cost A hs (fun _ => hf)
  refine Z.translate hs htop hu (x:=0) (y:=0) (Or.inl rfl) hA hA ?_
    (fun _ _ => Cable.Agrees.coat_common (fun _ _ _ _ => rfl) _)
    (ψ:=fun _ => 1) ?_ (Z.center_eq A hs hA) ?_
  · exact fun _ _ => (Primal.symmetric Z.valid.length (physical n r m) _ f).coat_symm _
  · exact ⟨fun _ => 1,⟨differentiableOn_const _,fun _ _ => by simp⟩,fun _ _ => by simpa using Z.upper⟩
  intro t ht
  rw [one_mul];exact Z.unmarked A hs hA t ht u₀

end Zone

end Rain


end Track
end Mol
end Plaquette
