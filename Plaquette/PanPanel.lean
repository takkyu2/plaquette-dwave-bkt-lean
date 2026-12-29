module

public import Plaquette.PanLeader
public import Plaquette.PanPower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! One finite-volume statement with the physical helicity modulus and both pointwise and averaged correlations. -/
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

def strip (c : ℕ) (x y : Site n) (s : ℝ) :=
  1/200 * (1+(R (x-y):ℝ))^(-faster c) ≤ s ∧
    s ≤ 1/3 * (1+(R (x-y):ℝ))^(-slow c)

def Regional (c : ℕ) (G : Cell (Orb r m) (Inside r m q) (Channel m q)) (β g u : ℝ) (n : ℕ) :=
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
    (hp : Compared (hub P r m q) P.β (scaleD P) (index P c z₀) t n) :
    Regional c (hub P r m q) P.β P.g (strength P) n := by
  refine ⟨h.calibrated ht hz hp,?_⟩
  intro x y hd
  obtain ⟨hl,hu,_⟩ := h.natural_range hz
  have hs := fun i j => clean h.cell_count hl hu x y h.weight h.max_weight (hp.2 x y hd i j)
  refine ⟨hs,average_above (fun i j => (hs i j).1),?_⟩
  apply le_trans (le_abs_self _)
  refine average_bound _ _ _ _ _ _ ?_
  intro i j
  have hx := hs i j
  rw [abs_of_nonneg ((by positivity : 0 ≤ 1/200 * (1+(R (x-y):ℝ))^(-faster c)).trans hx.1)]
  exact hx.2

end Window

end Track
end Plaquette
