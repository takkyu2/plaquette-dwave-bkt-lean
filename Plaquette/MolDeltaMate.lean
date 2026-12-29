module

public import Plaquette.MolDeltaDisk
public import Plaquette.MolFerryMarked
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The principal and marked arc estimates for the true Hubbard traces. -/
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

namespace Tide
open Angular

open Plaquette.Mol.Cellar.Wire.Vapor
variable {s s' : ℝ}

variable {k : ℕ} (hg : P.g ≤ Hydro.cap (Label m)) (ht : Thick c r m)
  (hn : Large (expense P r m c) n r m)

variable {b₀ : Bool} {u₀ : Winding} {K L : ℝ}

variable {X : Matter n r m} {T D : ℝ} {o : Winding}

open Coarse.Sky
variable {M δ₀ : ℝ}
  (Z₀ : Rain.Zone P B σ δ₀ K M L) (hs : |s-P.γ| < δ₀)
  (hp : Pick P σ n r m c k s)
  (hN : Rain.Stage n (Track.width P c))

variable (he : lowError (expense P r m c) n) (hT : Charge.rate (hub (vary P σ s) r m c) P.β ≤ T)

def Sample (X : Matter n r m) :=
  X = 1 ∨ ∃ (x y : Site n), x ≠ y ∧
    ∃ i j : Copy m, X = observable (corner r i) (corner r j) x y

theorem Sample.visible (hx : Sample X) : Bank.Visible X := by
  rcases hx with he|⟨x,y,_,i,j,he⟩
  · exact Or.inl he
  exact Or.inr ⟨_,_,_,_,he⟩

include Z₀ hs hN
theorem sample_pair (hbig : 53760000 ≤ n) (hx : Sample X) (hu : Horizon.near n (twice u₀)) :
    Rain.AnalyticPair P c σ s (Rain.wide (Track.width P c) K) (window n (Track.width P c) L) (block none X) (twice u₀) := by
  rcases hx with rfl|⟨x,y,hxy,i,j,rfl⟩
  · rw [one_block];exact (Z₀.loop hs hN hu).expand _ Z₀.upper
  exact Z₀.any_pair hs hN hu hbig hxy i j

def base (P : Tuning) (n r m : ℕ) (c : ℝ) := series P c (1:Matter n r m) false 0

include he hT hp hn in
theorem reference :
    let Q := vary P σ s
    Brook.Arc (window n (Track.width P c) L) (sized K n r) (bottom (expense P r m c))
      (1/(Plaquette.side n:ℝ)^2) (Bank.toll (expense P r m c) T/(Plaquette.side n:ℝ)^2)
      (weight Q n r m c) k (base Q n r m c) (Closed Q n r m c) := by
  intro Q
  have hc := fixed P σ s r m c
  have hh := hn
  rw [← hc] at he hh ⊢
  refine ⟨pos ..,?_,disk_input hn Z₀ hs hp hN,(analytic _ _ _ _ _).continuous,
    (analytic _ _ _ _ _).continuous,?_⟩
  · rw [atZero]
    exact (central (Z₀.center hs) hh.error).1
  exact charged (Z₀.center hs) (X:=(1:Matter n r m)) (o:=0) (b₀:=true)
    (Or.inl rfl) (Or.inl rfl) he hT

include he hT in
theorem numerator (hbig : 53760000 ≤ n) (hx : Sample X) (ho : Horizon.near n o) :
    let Q := vary P σ s
    ∃ G₀, Brook.Mate (window n (Track.width P c) L) (Rain.wide (Track.width P c) K*2) (1/(Plaquette.side n:ℝ)^2)
      (Bank.toll (expense P r m c) T/(Plaquette.side n:ℝ)^2)
      (weight Q n r m c) (Closed Q n r m c) (series Q c X false o) G₀ := by
  intro Q
  have hc := fixed P σ s r m c
  rw [← hc] at he ⊢
  by_cases h₂ : o ∈ Set.range twice
  · obtain ⟨w,rfl⟩ := h₂
    have hv := fit_series Z₀.valid (window_pos Z₀.valid.rate Z₀.half.1 n)
      (sample_pair Z₀ hs hN hbig hx ho)
    exact ⟨series Q c X true (twice w),(analytic _ _ _ _ _).continuous,(analytic _ _ _ _ _).continuous,
      (analytic _ _ _ _ _).differentiableOn,fun z hz => (hv z hz).2.2,
      charged (Z₀.center hs) (b₀:=true) hx.visible (Or.inl rfl) he hT⟩
  refine ⟨fun _ => 0,(analytic _ _ _ _ _).continuous,continuous_const,differentiableOn_const _,?_,
    charged (Z₀.center hs) (b₀:=false) hx.visible (Or.inr h₂) he hT⟩
  intro z _
  rw [norm_zero]
  exact mul_nonneg (by linarith [Z₀.upper,Rain.wide_le (Track.width P c) K]) (norm_nonneg _)

end Tide

end Track
end Mol
end Plaquette
