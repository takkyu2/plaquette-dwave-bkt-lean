module

public import Plaquette.MolPanPower
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Exponential precision in the winding series gives algebraic bounds up to the diameter. -/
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

def strip (c : ℝ) (x y : Site n) (s : ℝ) :=
  1/320 * (1+(R (x-y):ℝ))^(-faster c) ≤ s ∧
    s ≤ 1/3 * (1+(R (x-y):ℝ))^(-slow c)

def Regional (c : ℝ) (G : Cell (Molecule.Orb r m) (Molecule.Inside r m) (Molecule.Channel m)) (β g u : ℝ) (n : ℕ) :=
  (∀ i, 99/100 * ((c:ℝ)*g^2 * u) ≤ stiffness G n none β i ∧
        stiffness G n none β i ≤ 101/100 * ((c:ℝ)*g^2 * u)) ∧
  ∀ x y : Site n, 13440000 ≤ R (x-y) →
    (∀ i j, strip c x y (corr G none β (corner r i) (corner r j) x y)) ∧
    strip c x y (avgCorr G (corner r) none β x y)

variable {t : ℝ}
namespace Window
include h
theorem cell_count : (0:ℝ) < c :=
  (sq_pos_of_pos (Big.pos (show Big mega from le_rfl))).trans_le h.large

theorem region (ht : t ≤ 1/1000) (hz : z₀ ∈ Theta.interval (width P c))
    (hp : Compared (hub P r m c) P.β (scaleD P) (index P c z₀) t n) :
    Regional c (hub P r m c) P.β P.g (strength P) n := by
  refine ⟨h.calibrated ht hz hp,?_⟩
  intro x y hd
  obtain ⟨hl,hu,_⟩ := h.natural_range hz
  have hs := fun i j => clean h.cell_count hl hu x y h.weight h.max_weight (hp.2 x y hd i j)
  refine ⟨hs,average_above (fun i j => (hs i j).1),?_⟩
  apply le_trans (le_abs_self _)
  refine average_bound _ _ _ _ _ _ ?_
  intro i j
  have hx := hs i j
  rw [abs_of_nonneg ((by positivity : 0 ≤ 1/320 * (1+(R (x-y):ℝ))^(-faster c)).trans hx.1)]
  exact hx.2

end Window

end Track
end Mol
end Plaquette
