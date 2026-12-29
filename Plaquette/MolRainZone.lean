module

public import Plaquette.MolVaporPacked
public import Plaquette.RainPacket
public import Plaquette.RainFit
public import Plaquette.MolPanState
public import Plaquette.StemModel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! One fixed Gaussian width and one complex radius throughout a real interval of chemical potentials. -/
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

include h in
theorem shifted (hs : |s| ≤ 201/500) : Window (vary P σ s) B σ :=
  ⟨h.large,h.length,h.fits,h.lambda,h.cutoff,h.e,h.count,h.cap,adjust h.ok hs⟩

include h in
theorem reserve : 2*Track.width P c ≤ capacity c := h.spare

structure Zone (P : Tuning) (B : Provision c r m) (σ δ₀ K M L : ℝ) : Prop where
  valid : Window P B σ
  base : 0 < δ₀
  upper : 1 ≤ K
  table : Vapor.Board P σ (Label m) (Copy m) P.γ (2*δ₀) K
  near : ∀ y, |y-P.γ| < 2*δ₀ → |y| ≤ 201/500 ∧
    Fog.Near (capacity c) (Track.width P c) (Track.width (vary P σ y) c)
  budget : (markedFee P (Label m) (Copy m) K)^Fintype.card (Fin (r+1)) ≤ M
  full : Real.exp (50*capacity c^2) ≤ M
  half : Fog.Ready (capacity c) M δ₀ L

include h in
theorem stable (hp : |P.γ| < 201/500) :
    ∀ᶠ y in 𝓝 P.γ, |y| ≤ 201/500 ∧
      Fog.Near (capacity c) (Track.width P c) (Track.width (vary P σ y) c) := by
  have ht : Continuous (fun y : ℝ => Track.width (vary P σ y) c) := by
    dsimp only [Track.width,squareSize,Tuning.jxy,Tuning.b,vary]
    fun_prop
  have hu := ht.tendsto P.γ
  rw [home h.ok.setting] at hu
  obtain ⟨ha,hb,_⟩ := width_range h.large h.ok.setting
  filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hp),
    hu.eventually (Fog.close ha hb)] with y hy hne
  have h' := shifted h hy.le
  obtain ⟨ha',hb',_⟩ := width_range h'.large h'.ok.setting
  exact ⟨hy.le,hne ha' hb'⟩

end Rain


end Track
end Mol
end Plaquette
