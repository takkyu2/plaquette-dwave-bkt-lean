module

public import Plaquette.MolBarPair
public import Plaquette.MolLaceCanonical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! One charge-sector value of K controls both axes and all sampled distances. -/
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

open River
variable (hk : Range n r m k) (hb : Bridge P n r m c k)
  {G : Cell (Molecule.Orb r m) (Molecule.Inside r m) (Molecule.Channel m)} {a₁ : ℝ}
  (ha : Bank.Offset G (hub P r m c) a₁)

open Horizon PairLimit
variable {α u₁ z₁ t₁ : ℝ} (h₁ : 0 < t₁) (h₂ : t₁ ≤ 1/100000)
  (he : River.allowance (expense P r m c) (2*bound c) n ≤ t₁)
  (hK : c ≤ K) (hM : K ≤ bound c)
  (hc : Compared (hub P r m c) P.β (scaleD P) K t₁ n)

def Panel (c : ℝ) (G : Cell (Molecule.Orb r m) (Molecule.Inside r m) (Molecule.Channel m))
    (β g α u t : ℝ) (n k : ℕ) :=
  1/256 < α ∧ α ≤ 1/4 ∧ 5 ≤ u ∧ u ≤ 18 ∧
  ∃ K, c ≤ K ∧ K ≤ bound c ∧ |K-β*(c*g^2*u)| ≤ (β*(c*g^2*u))⁻¹ ∧
    (∀ i, (99/100*(c*g^2*u) ≤ stiffness G n (some k) β i ∧
      stiffness G n (some k) β i ≤ 101/100*(c*g^2*u)) ∧
      |β*stiffness G n (some k) β i - variance K| ≤ 5*t*variance K) ∧
    SpinWave.Controls G (some k) β n K (5*t) ∧
    ∀ x y : Site n, x ≠ y → (∀ i j : Copy m, Sample (observable (corner r i) (corner r j) x y)) →
      (∀ i j, AtPair c K α x y (corr G (some k) β (corner r i) (corner r j) x y)) ∧
      AtPair c K α x y (avgCorr G (corner r) (some k) β x y)

include h hk hb ha h₁ h₂ he
theorem panel (hn : 53760000 ≤ n)
    (hv : Horizon.MolPrepared (expense P r m c) (bound c) t₁ n (Track.width P c)) :
    Panel c G P.β P.g (scaleD P) (strength P) t₁ n k := by
  obtain ⟨ε,htune,hr⟩ := hv
  have hp := hr _ h.weight h.max_weight
  obtain ⟨A,L,z,ht⟩ := h.all_at hp.nonneg htune
  have hz := ht.2.2.1
  obtain ⟨hl,hu,hk'⟩ := h.natural_range hz
  have hc := h.compare h₁ (by linarith : t₁ ≤ 1/1000) hk' hp (h.together ht)
  refine ⟨h.weight,h.max_weight,h.strength_range.1,h.strength_range.2,_,hl,hu,?_,fun i =>
    ⟨calibrated h hk hb ha h₁ h₂ he hl hu hc hz rfl i,
      response h hk hb ha h₁ h₂ he hl hu hc i⟩,
    fixed_test h hk hb ha h₂ he hl hu (SpinWave.test_bound hp h₁ (by linarith) hk'
      (h.together ht).1 (Seam.grand n r m)),?_⟩
  · rw [← h.factor]
    exact fine h.rate hz
  intro x y hne hh
  exact pairs h hk hb ha h₂ he hl hu hc hn hne hh

end Tide

end Track
end Mol
end Plaquette
