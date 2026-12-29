module

public import Plaquette.PanInputs
public import Plaquette.JadeThree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! No spatial symmetry is needed to reverse the currents. The reserve lists may depend on the site. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Track
open Cellar Wire Square Beads Harmonic
variable {n r m q : ℕ} {a b : Bool} {x y : Site n} {i j : Fin (r+1)}

variable {e f : Bond n} {p t : Leg n r} {u v : Point n r}

variable (hr : 2 ≤ r) {w : Freq (Leg n r)} {z : Current n}

open Matrix Tensor Plaquette.Lattice Crown
set_option synthInstance.maxSize 4096
variable (hm : 2*q+1 < m+1) (P : Tuning) {g lam U d μ : ℝ} {i₀ j₀ : Copy m}

variable {δ R₀ σ ε X₀ a₀ : ℝ} {P : Tuning}
  (hP : Regular P (Label m) (ShiftSet q) δ R₀ σ)
  (F : Point n r → ℕ → Copy m)

open Filter Topology Coarse.Choices Seed.Coat Veil
variable {c : ℕ} {γ β : ℝ} {l : Local.Levels} {l₀ : ℝ}

open Flux
variable {B : Provision c r m q} (h : Window P B σ)

open Horizon
variable {A₀ H₀ : Errors n} {L₀ K M α : ℝ} {j₁ : ℕ} {z₀ : ℝ}

open LineSeries
theorem turned_back {κ E : Type} [DecidableEq κ] [Fintype κ] [Nonempty κ]
    [Fintype E] [DecidableEq E] {B₀ Y₀ : Sq κ}
    (hb : B₀.IsSymm) (hy : Y₀.IsSymm) (D : Finset E) (R : E → Sq κ) (j : Freq E) :
    LineSeries.amplitude D B₀ R Y₀ (-j) = LineSeries.amplitude D B₀ R Y₀ j := by
  have ha {T : Type} [InvolutiveNeg T] (f : E → T) :
      paint (Equiv.refl E) (fun _ => true) T f = -f := by
    funext e
    change paint (Equiv.refl E) _ _ f ((Equiv.refl E) e) = _
    rw [paint_at]
    rfl
  apply Complex.ofReal_inj.mp
  rw [← ha j]
  refine paint_coeff (Equiv.refl E) (fun _ => true) (expansion D B₀ R Y₀)
    (expansion D B₀ R Y₀) ?_ j
  intro z
  rw [ha]
  exact sym_trace hb hy _ _ _

theorem time_even : Angular.EvenAt (activity hr hm F P) := by
  intro A j
  simp only [activity,Wire.electronic,Beads.roll,Wire.extract]
  have hn : spread (Fin (r+1)) (-j) = -spread (Fin (r+1)) j := rfl
  rw [hn]
  exact congrArg (· * _) (turned_back (base_symmetric ..) (source_symmetric ..) _ _ _)

namespace Window
include h
theorem angular (fresh : ∀ v, Fresh (F v) P.p) :
    ∀ᶠ N in atTop, ∀ θ, ∃ t : ℝ, 0 < t ∧
    Angular.polynomial (activity h.length B.population F P) θ N univ = ↑t := by
  have hc : Cable.ChainFits (capacity c) (Fintype.card (Fin (r+1))) := by simpa using h.fits
  obtain ⟨ha,hb,_⟩ := width_range h.large h.ok.setting h.lambda h.lambda'
  exact Angular.positive ha (activity_inputs h.length P _ _ _)
    (Cable.coat_budget ha hb hc (h.active F fresh)) (time_even h.length B.population F)

end Window

end Track
end Plaquette
