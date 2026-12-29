module

public import Plaquette.MolRainStage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Common normalization, odd selection and holomorphic comparison in a single box. -/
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
include Z hs htop hu in
theorem translate {A H : ℝ → Errors n} {U V : ℂ → Seed.Coat.Part n → Current n → ℂ}
    {ψ : ℝ → ℝ} {X : InsertOp n r m}
    (hxy : x=y ∨ 13440000 ≤ Plaquette.R (x-y))
    (ha : Mist.Line L (Track.width P c) A U) (hb : Mist.Line L (Track.width P c) H V)
    (sym : ∀ t, |t| < L → Symm (A t)) (comm : ∀ t, |t| < L → Common x y (A t) (H t))
    (hp : Air.Holds s δ₀ K ψ)
    (hf : ∀ t, |t| < L → cut (vary P σ (s+t)) c (1:InsertOp n r m) 0 =
        common Z.valid.length (vary P σ (s+t)) n m * exactSum (Track.width P c) (packet (A t)) 0 0 0)
    (hg : ∀ t, |t| < L → cut (vary P σ (s+t)) c X (twice u₀) =
        ψ (s+t)*common Z.valid.length (vary P σ (s+t)) n m *
          exactSum (Track.width P c) (packet (H t)) x y u₀) :
    AnalyticPair P c σ s K (Sky.window n (Track.width P c) L) X (twice u₀) := by
  obtain ⟨d,k,ε,w₀,h₁,h₂,he,hw⟩ := htop
  have hr := Mist.reach_disk h₁ h₂ ha.pos
  have hq := ((Z.volume_pair hs n hp).restrict (hr.trans Z.half.2.1.le)).mul
    (Fog.transfer h₁ h₂ he ha hb sym comm (hw u₀ hu) hxy)
  refine (hq.scale (dim n r m) (dim n r m) le_rfl).congr ?_ ?_
  · intro t ht
    rw [record,hf _ (ht.trans_le hr),expanded]
    simp only [Complex.ofReal_mul];ring
  intro t ht
  rw [record,hg _ (ht.trans_le hr),expanded]
  simp only [Complex.ofReal_mul];ring

end Zone

end Rain


end Track
end Mol
end Plaquette
