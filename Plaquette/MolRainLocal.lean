module

public import Plaquette.MolRainZone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! All shifted centers in a neighborhood admit the same local holomorphic bounds. -/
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

include h in
theorem zone (hp : |P.γ| < 201/500) : ∃ δ K M L, Zone P B σ δ K M L := by
  obtain ⟨K,hK,hk⟩ := (Vapor.table h.ok h.ok.setting.reference.inside).hold
  obtain ⟨d,hd,hd'⟩ := Metric.mem_nhds_iff.mp (stable h hp)
  obtain ⟨e,⟨he,he'⟩,ht⟩ := (((show ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e from self_mem_nhdsWithin).and
    (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd) :
     ∀ᶠ e : ℝ in 𝓝[>] 0, e < d)).and hk).exists
  let A := (markedFee P (Label m) (Copy m) K) ^ Fintype.card (Fin (r+1))
  let H := Real.exp (50*capacity c^2)
  obtain ⟨L,hL⟩ := Fog.exists_ready (capacity_big h.large)
    (show 0 ≤ max A H by unfold H; positivity) (half_pos he)
  refine ⟨e/2,K,max A H,L,h,half_pos he,hK,by rwa [show 2*(e/2)=e by ring],
    fun y hy => hd' ?_,le_max_left ..,le_max_right ..,hL⟩
  rw [Metric.mem_ball,Real.dist_eq]
  linarith

namespace Zone
include Z hs
theorem board : Vapor.Board P σ (Label m) (Copy m) s δ₀ K :=
  Vapor.slide Z.table (by linarith)

theorem within (ht : |v₀| < δ₀) :
    Window (vary P σ (s+v₀)) B σ ∧
    Fog.Near (capacity c) (Track.width P c) (Track.width (vary P σ (s+v₀)) c) := by
  obtain ⟨ha,hb⟩ := Z.near (s+v₀) (by
    rw [show s+v₀-P.γ=s-P.γ+v₀ by ring];linarith [abs_add_le (s-P.γ) v₀])
  exact ⟨shifted Z.valid ha,hb⟩

theorem center : Window (vary P σ s) B σ :=
  shifted Z.valid (Z.near s (by linarith [Z.base])).1

theorem cost (hf : ∀ v, Fresh (F v) P.p) :
    ∃ Q, Mist.Line L (Track.width P c)
      (fun t => Cable.coat (Track.width P c) (activity Z.valid.length F
        (vary P σ (s+t)))) Q := by
  have hq := Z.valid
  have hu := Vapor.loose (Z.board hs) Z.upper hq.ok.matchL
    (layout n hq.length) (allShifts m) (installAll n r m) F Z.budget
  have hc : Cable.ChainFits (capacity c) (Fintype.card (Fin (r+1))) := by simpa using hq.fits
  refine Fog.line hu hq.rate (reserve hq) Z.full Z.half hc
    (fun _ _ => activity_inputs hq.length _ _ _ _) ?_
  intro t ht
  obtain ⟨ht',hn⟩ := Z.within hs ht
  obtain ⟨ha,hb,_⟩ := width_range ht'.large ht'.ok.setting
  exact ⟨_,ha,hb,hn,ht'.active F hf⟩

end Zone

end Rain


end Track
end Mol
end Plaquette
