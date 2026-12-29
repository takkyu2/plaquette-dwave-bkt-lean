module

public import Plaquette.MolRingCanonical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The grand and canonical limits have one width, independent of the sequence and parity. -/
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

variable {k : ℕ} {T v ρ x₀ y₀ : ℝ} {f : ℕ → Copy m}

variable {δ₀ K M L : ℝ} {i D : ℕ}
  (Z₀ : Rain.Zone P B σ δ₀ K M L) (hf : Fresh f P.p)
  (hs : |s-P.γ| < δ₀)

variable {V : ℝ → ℝ} (hv : FullProfile P σ r m c V)

open Horizon
variable {j : ℕ → ℕ} {a : ℕ → ℝ} {u : ℕ → ℝ}

include h hv in
theorem common (hg : P.g ≤ Hydro.cap (Label m)) (ht : Thick c r m) (hs : s ∈ fieldBand) :
    ∃ K, 0 < K ∧ |K-theory (vary P σ s) c| ≤ (theory (vary P σ s) c)⁻¹ ∧
      Tendsto (fun n => stiffness (hub (vary P σ s) r m c) n none P.β false)
        atTop (𝓝 (PairLimit.variance K/P.β)) ∧
      (0.90 ≤ grandDensity P V s → grandDensity P V s ≤ 1.10 → ∀ j : ℕ → ℕ,
        Tendsto (fun n => density n r m (j n)) atTop (𝓝 (grandDensity P V s)) →
        Tendsto (fun n => stiffness (neutral P r m c) n (some (j n)) P.β false)
          atTop (𝓝 (PairLimit.variance K/P.β))) := by
  obtain ⟨f,_,hf⟩ := Crown.reserve (J:=Label m) (false,0) (enough_labels h.ok)
  obtain ⟨u,hu⟩ := fixed_reading h hf hs
  have hx := Rain.shifted h (in_range hs)
  obtain ⟨K,hK,hK',hS,hgK⟩ := fixed_signature (u:=u) hx hf hu
  refine ⟨K,hK,hK',hgK,?_⟩
  intro hl hu' j hd
  exact pinned_signature h hg ht hd hl hu' hs hv rfl hf hu hK hS

end Tide
end Track
end Mol
end Plaquette
