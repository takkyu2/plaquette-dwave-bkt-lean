module

public import Plaquette.MolFerryWide
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Endpoint transport in the reduced current sum and exact rescaling to the electron trace. -/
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
theorem via {z : Site n} {A H : ℝ → Errors n} {U V : ℂ → Seed.Coat.Part n → Current n → ℂ}
    {ψ : ℝ → ℝ} {X : InsertOp n r m}
    (hxz : 13440000 ≤ Plaquette.R (x-z)) (path : Ferry.Walk x z y Ferry.length)
    (ha : Mist.Line L (Track.width P c) A U) (hb : Mist.Line L (Track.width P c) H V)
    (sym : ∀ t, |t| < L → Symm (A t)) (comm : ∀ t, |t| < L → Common x z (A t) (H t))
    (hp : Air.Holds s δ₀ K ψ)
    (hf : ∀ t, |t| < L → cut (vary P σ (s+t)) c (1:InsertOp n r m) 0 =
        common Z.valid.length (vary P σ (s+t)) n m * exactSum (Track.width P c) (packet (A t)) 0 0 0)
    (hg : ∀ t, |t| < L → cut (vary P σ (s+t)) c X (twice u₀) =
        ψ (s+t)*common Z.valid.length (vary P σ (s+t)) n m *
          exactSum (Track.width P c) (packet (H t)) x y u₀) :
    AnalyticPair P c σ s (wide (Track.width P c) K) (Sky.window n (Track.width P c) L) X (twice u₀) := by
  obtain ⟨d,k,ε,w₀,h₁,h₂,he,hw⟩ := htop
  have hr := Mist.reach_disk h₁ h₂ ha.pos
  have hq := ((Z.volume_pair hs n hp).restrict (hr.trans Z.half.2.1.le)).mul
    (path.translate h₁ h₂ he (Fog.odd_line h₁.big ha) (Fog.odd_line h₁.big hb)
      (fun t ht => packet_symm (sym t ht)) (fun t ht => packet_common (comm t ht)) (hw u₀ hu) hxz)
  refine enlarge Z.upper (M:=K * Ferry.feeAt (Track.width P c) Ferry.length) ?_ ?_
  · have hk := (Z.upper.trans (wide_le (Track.width P c) K))
    exact (le_max_right K _).trans (by unfold wide at *;linarith)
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
