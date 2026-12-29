module

public import Plaquette.JadeClose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A common Gaussian normalization for distinct endpoints at all separations. -/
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

def chart (c : ℕ) (K α : ℝ) (x y : Site n) (s : ℝ) :=
  (52/100*α ≤ gain K x y*s ∧ gain K x y*s ≤ 111/100*α) ∧
  1/300 * (1+(R (x-y):ℝ))^(-faster c) ≤ s ∧ s ≤ 1/3 * (1+(R (x-y):ℝ))^(-slow c)

theorem chart_of (hc : (0:ℝ) < c) (hl : (c:ℝ) ≤ K) (hu : K ≤ bound c)
    (hm : 1/144 < α) (hn : α ≤ 1/4) {s : ℝ}
    (hs : 52/100*α ≤ gain K x y * s ∧ gain K x y * s ≤ 111/100*α) :
    chart c K α x y s := by
  obtain ⟨ha,hb⟩ := scaled hc hl hu x y
  have hp := gain_pos K x y
  refine ⟨hs,?_,?_⟩
  · refine (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 1/300)).trans ?_
    rw [← div_eq_mul_inv,div_le_iff₀ hp];linarith [hs.1]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 1/3))
  rw [← div_eq_mul_inv,le_div_iff₀ hp];linarith [hs.2]

include h in
theorem Window.whole {t : ℝ} (hn : 53760000 ≤ n)
    (hc : Compared (hub P r m q) P.β (scaleD P) K t n)
    (hl : (c:ℝ) ≤ K) (hu : K ≤ bound c) (hne : x ≠ y) (i j : Copy m) :
    chart c K (scaleD P) x y (corr (hub P r m q) none P.β (corner r i) (corner r j) x y) := by
  apply chart_of h.cell_count hl hu h.weight h.max_weight
  have hp := scaleD_pos h.ok
  rcases le_total 13440000 (R (x-y)) with hd|hd
  · obtain ⟨h₁,h₂⟩ := hc.2 x y hd i j
    exact ⟨(show 52/100*scaleD P ≤ 89/100*scaleD P by linarith).trans h₁,h₂⟩
  obtain ⟨ha,hb⟩ := h.near_pair hc hl hn hne hd i j
  have hg := gain_tiny h.large hl (hd.trans (by decide))
  exact ⟨ha.trans (le_mul_of_one_le_left ((by positivity : 0 ≤ 52/100*scaleD P).trans ha)
    (short_gain (h.cell_count.trans_le hl) _ _)),
    (mul_le_mul_of_nonneg_left hb (gain_pos ..).le).trans
    ((mul_le_mul_of_nonneg_right hg hp.le).trans (by linarith))⟩

end Track
end Plaquette
