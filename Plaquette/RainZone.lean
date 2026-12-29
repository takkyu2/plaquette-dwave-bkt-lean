module

public import Plaquette.PanState
public import Plaquette.RainFit
public import Plaquette.RainPacket
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! One fixed Gaussian width and one complex radius throughout a real interval of chemical potentials. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Track
open Cellar Wire Square Beads Harmonic
variable {n r m q : ℕ} {a b : Bool} {x y : Site n} {i j : Fin (r+1)}

variable {e f : Bond n} {p t : Leg n r} {u v : Point n r}

variable (hr : 2 ≤ r) {w : Freq (Leg n r)} {z : Current n}

open Matrix Tensor Plaquette.Lattice Crown
set_option synthInstance.maxSize 4096
variable (hm : 2*q+1 < m+1) (P : Tuning) {g lam U d μ : ℝ} {i₀ j₀ : Copy m}

variable {δ R₀ σ ε X₀ a₀ : ℝ} {P : Tuning}
  (hP : Regular P (Label m) (ShiftSet q) δ R₀ σ)
  (F : Point n r → ℕ → Copy m)

open Filter Topology Coarse.Choices Seed.Coat Veil
variable {c : ℕ} {γ β : ℝ} {l : Local.Levels} {l₀ : ℝ}

open Flux
variable {B : Provision c r m q} (h : Window P B σ)

open Cellar.Wire.Vapor
namespace Rain
variable {s o d₀ K L M α δ₀ v₀ ε₀ : ℝ}

include h in
theorem shifted (hs : |s| ≤ 201/500) : Window (vary P σ s) B σ :=
  ⟨h.large,h.length,h.fits,h.links,h.lambda,h.lambda',h.cutoff,h.e,h.count,adjust h.ok hs⟩

include h in
theorem reserve : 2*Track.width P c ≤ capacity c := by
  have hd := (width_range h.large h.ok.setting h.lambda h.lambda').2.2
  have hu := (size_range h.ok.setting h.lambda h.lambda').2
  have hp : 4 ≤ capacity c := by
    have hv := h.large
    unfold capacity
    nlinarith [(show Big mega from le_rfl).two]
  have he : Track.width P c ^ 2 ≤ capacity c := by
    rw [hd,capacity,mul_comm (1000:ℝ)]
    exact mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)
  nlinarith [sq_nonneg (capacity c-2),mul_nonneg (show 0 ≤ capacity c-4 by linarith) (show 0 ≤ capacity c by linarith)]

structure Zone (P : Tuning) (B : Provision c r m q) (σ δ₀ K M L : ℝ) : Prop where
  valid : Window P B σ
  base : 0 < δ₀
  upper : 1 ≤ K
  table : Vapor.Board P σ (Label m) (ShiftSet q) P.γ (2*δ₀) K
  near : ∀ y, |y-P.γ| < 2*δ₀ → |y| ≤ 201/500 ∧
    Fog.Near (capacity c) (Track.width P c) (Track.width (vary P σ y) c)
  budget : (markedFee P (Label m) (ShiftSet q) K)^Fintype.card (Fin (r+1)) ≤ M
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
  obtain ⟨ha,hb,_⟩ := width_range h.large h.ok.setting h.lambda h.lambda'
  filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hp),
    hu.eventually (Fog.close ha hb)] with y hy hne
  have h' := shifted h hy.le
  obtain ⟨ha',hb',_⟩ := width_range h'.large h'.ok.setting h'.lambda h'.lambda'
  exact ⟨hy.le,hne ha' hb'⟩

end Rain


end Track
end Plaquette
