module

public import Plaquette.MolJadeChart
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Cell averages and individual molecules in a single common comparison. -/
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

def Across (c : ℝ) (G : Cell (Molecule.Orb r m) (Molecule.Inside r m) (Molecule.Channel m)) (β α K : ℝ) (n : ℕ) :=
  ∀ x y : Site n, x ≠ y →
    (∀ i j, chart c K α x y (corr G none β (corner r i) (corner r j) x y)) ∧
    chart c K α x y (avgCorr G (corner r) none β x y)

include h in
theorem Window.across {t : ℝ} (hn : 53760000 ≤ n)
    (hc : Compared (hub P r m c) P.β (scaleD P) K t n)
    (hl : (c:ℝ) ≤ K) (hu : K ≤ bound c) :
    Across c (hub P r m c) P.β (scaleD P) K n := by
  intro x y hne
  have hs := h.whole hn hc hl hu hne
  have hp := gain_pos K x y
  refine ⟨hs,chart_of h.cell_count hl hu h.weight h.max_weight ?_⟩
  rw [← div_le_iff₀' hp,← le_div_iff₀' hp]
  refine ⟨average_above (fun i j => (div_le_iff₀' hp).mpr (hs i j).1.1),?_⟩
  refine (le_abs_self _).trans (average_bound _ _ _ _ _ _ ?_)
  intro i j
  have hb := (hs i j).2.1
  rw [abs_of_nonneg ((by positivity : 0 ≤ 1/520 * (1+(R (x-y):ℝ))^(-faster c)).trans hb)]
  exact (le_div_iff₀' hp).mpr (hs i j).1.2

end Track
end Mol
end Plaquette
