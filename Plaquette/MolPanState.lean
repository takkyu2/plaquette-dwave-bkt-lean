module

public import Plaquette.LaceMass
public import Plaquette.MolJadeAcross
public import Plaquette.BarFine
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! A common width and algebraic bounds from the microscopic seven-site Tuning. -/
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

def Measured (c : ℝ) (G : Cell (Molecule.Orb r m) (Molecule.Inside r m) (Molecule.Channel m))
    (β g α u : ℝ) :=
  0 < slow c ∧ 1/256 < α ∧ α ≤ 1/4 ∧ 5 ≤ u ∧ u ≤ 18 ∧
  ∀ t : ℝ, 0 < t → t ≤ 1/1000 →
  ∀ᶠ n in atTop, Regional c G β g u n ∧
    ∃ K, (c:ℝ) ≤ K ∧ K ≤ bound c ∧
      |K-β*(c*g^2*u)| ≤ (β*(c*g^2*u))⁻¹ ∧
      1999/2000 * (β * ((c:ℝ)*g^2*u)) ≤ K ∧ K ≤ 2001/2000 * (β * ((c:ℝ)*g^2*u)) ∧
      Compared G β α K t n ∧ SpinWave.Controls G none β n K (4*t) ∧ Across c G β α K n

include h in
theorem Window.measured :
    Measured c (hub P r m c) P.β P.g (scaleD P) (strength P) := by
  have hp := h.cell_count
  refine ⟨by unfold slow;positivity,h.weight,h.max_weight,h.strength_range.1,h.strength_range.2,?_⟩
  intro t ht hu
  obtain ⟨E,he,he',hs⟩ := tuning h.rate
  filter_upwards [eventually_ge_atTop 53760000,hs,Horizon.prepare (expense P r m c) (bound c) (scaleD_pos h.ok) he he' ht]
    with n h₀ hn hv
  obtain ⟨A,L,z,ha⟩ := h.all_at (he' n) hn
  have hz := ha.2.2.1
  obtain ⟨hl,hr,hk⟩ := h.natural_range hz
  have hd := h.compare ht hu hk hv (h.together ha)
  refine ⟨h.region hu hz hd,_,hl,hr,?_,?_,?_,hd,
    SpinWave.test_bound hv ht (by linarith) hk (h.together ha).1 (Seam.grand n r m),h.across h₀ hd hl hr⟩
  · rw [← h.factor,index]
    exact Plaquette.Track.fine h.rate hz
  · rw [← h.factor,index]
    linarith only [(Plaquette.Track.corrected_range h.rate hz).1]
  rw [← h.factor,index]
  linarith only [(Plaquette.Track.corrected_range h.rate hz).2]


end Track
end Mol
end Plaquette
