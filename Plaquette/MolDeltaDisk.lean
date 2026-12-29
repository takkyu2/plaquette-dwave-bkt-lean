module

public import Plaquette.MolDeltaPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A single nonvanishing reference partition function at each prescribed electron density. -/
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

def sized (K : ℝ) (n r : ℕ) := tariffR K r * (Plaquette.side n:ℝ)^2

theorem near_zero (n : ℕ) : Horizon.near n (twice 0) := by
  rw [Horizon.near,show twice 0=0 by ext;simp [twice]]
  simp [Harmonic.size]
  linarith [Nat.cast_nonneg (α:=ℝ) n]

include Z₀ hs hN
theorem fit_zero :
    let F₀ := Closed (vary P σ s) n r m c
    Air.Fit (window n (Track.width P c) L) (Rain.factor K n r) (K*2) F₀ F₀ := by
  have h₀ := Z₀.loop hs hN (near_zero n)
  rw [show twice 0=0 by ext;simp [twice]] at h₀
  refine fit_series Z₀.valid (window_pos Z₀.valid.rate Z₀.half.1 n) ?_
  rw [one_block]
  exact h₀

include hp hn in
theorem disk_input :
    Cloud.Input (window n (Track.width P c) L) (sized K n r) k
      (Closed (vary P σ s) n r m c) := by
  have hv : Large (expense (vary P σ s) r m c) n r m := by rw [fixed];exact hn
  have hu := valid_zero (Z₀.center hs) hv
  have hf := fit_zero Z₀ hs hN
  have hz : 0 < (Closed (vary P σ s) n r m c 0).re := by
    rw [atZero];exact hu
  refine ⟨window_pos Z₀.valid.rate Z₀.half.1 n,
    mul_pos (tariff_pos Z₀.upper _) (pow_pos (side_pos n) _),
    (analytic _ _ _ _ _).differentiableOn,hz,by rw [atZero,Complex.ofReal_im],?_,?_,minimum Z₀.valid hp⟩
  · intro z hm he
    have ha := (hf z hm).1
    rw [he,norm_zero,mul_zero] at ha
    exact hz.not_ge ((Complex.re_le_norm _).trans ha)
  intro z hm
  exact (hf z hm).2.1.trans (mul_le_mul_of_nonneg_right (price Z₀.upper n r) (norm_nonneg _))

end Tide

end Track
end Mol
end Plaquette
