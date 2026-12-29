module

public import Plaquette.DeltaQuot
public import Plaquette.MolDeltaMate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A quantitative comparison of canonical and grand canonical winding coefficients at a selected parameter. -/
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

def Bridge (P : Tuning) (n r m : ℕ) (c : ℝ) (k : ℕ) :=
  ∀ X : Matter n r m, Sample X → ∀ w, Horizon.near n w →
    |Bank.quotient (hub P r m c) P.β (some k) X w -
     Bank.quotient (hub P r m c) P.β none X w| ≤ 1/Brook.scale n^4

def Works (P : Tuning) (c : ℝ) (r m n : ℕ) (K L T : ℝ) :=
  Brook.Effective (window n (Track.width P c) L) (sized K n r) (bottom (expense P r m c))
    (Rain.wide (Track.width P c) K*2) (Bank.toll (expense P r m c) T) n

include Z₀ hs hp hN he hn hT in
theorem bridge (hbig : 53760000 ≤ n) (hk : k ∈ Bank.counts (Modes n r m)) (hr : Works P c r m n K L T) :
    Bridge (vary P σ s) n r m c k := by
  intro X hx w hw
  obtain ⟨a,b,e,h₁,h₂⟩ := hr
  obtain ⟨G₀,hg⟩ := numerator Z₀ hs hN he hT hbig hx hw
  have hd := (Brook.charge h₁ (reference hn Z₀ hs hp hN he hT) hg).trans h₂
  dsimp only [base,series] at hd
  rw [Bank.by_fourier _ _ _ _ hk,Bank.by_zero,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs] at hd
  exact hd

end Tide

end Track
end Mol
end Plaquette
