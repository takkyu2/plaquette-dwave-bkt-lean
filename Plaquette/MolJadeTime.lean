module

public import Plaquette.MolPanInputs
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Positive trigonometric approximants on the full molecular array. -/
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

open Matrix Tensor Crown
set_option synthInstance.maxSize 4096
variable (P : Tuning) {g C U d μ : ℝ} {i₀ j₀ : Copy m}



variable {δ R₀ σ ε X₀ a₀ : ℝ} {P : Tuning}
  (hP : Regular P (Plaquette.Track.Label m) (Copy m) δ R₀ σ)
  (F : Point n r → ℕ → Copy m)

open Filter Topology Coarse.Choices Seed.Coat Veil
variable {c γ β l₀ : ℝ} {l : Levels}

open Flux
variable {B : Provision c r m} (h : Window P B σ)

open Horizon
variable {A₀ H₀ : Errors n} {L₀ K M α : ℝ} {j₁ : ℕ} {z₀ : ℝ}

open LineSeries
theorem time_even : Angular.EvenAt (activity hr F P) := by
  intro A j
  simp only [activity,Wire.electronic,Beads.roll,Wire.extract]
  have hn : spread (Fin (r+1)) (-j) = -spread (Fin (r+1)) j := rfl
  rw [hn]
  exact congrArg (· * _) (Plaquette.Track.turned_back (base_symmetric ..) (source_symmetric ..) _ _ _)

namespace Window
include h
theorem angular (fresh : ∀ v, Fresh (F v) P.p) :
    ∀ᶠ N in atTop, ∀ θ, ∃ t : ℝ, 0 < t ∧
    Angular.polynomial (activity h.length F P) θ N univ = ↑t := by
  have hc : Cable.ChainFits (capacity c) (Fintype.card (Fin (r+1))) := by simpa using h.fits
  obtain ⟨ha,hb,_⟩ := width_range h.large h.ok.setting
  exact Angular.positive ha (activity_inputs h.length P _ _ _)
    (Cable.coat_budget ha hb hc (h.active F fresh)) (time_even h.length F)

end Window

end Track
end Mol
end Plaquette
