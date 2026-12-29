module

public import Plaquette.BarReady
public import Plaquette.PanState
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Absolute error of the scale used in both observables. -/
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

theorem fine (ha : Big a₀) (hz : z₀ ∈ Theta.interval a₀) :
    |Theta.root a₀ z₀^2 - 2*a₀^2| ≤ (2*a₀^2)⁻¹ := by
  have h := ha.pos
  have hv : 0 < Theta.target a₀ - z₀ :=
    (Theta.Width.low_pos ha).trans_le (Theta.Width.limits ha hz).1
  have he : Theta.root a₀ z₀^2 - 2*a₀^2 = 4*a₀^2 * z₀ * (Theta.root a₀ z₀^2) := by
    rw [Theta.Width.square ha hz]
    field_simp
    rw [Theta.target]
    field_simp
    ring
  have hk := pow_le_pow_left₀ (h.le.trans (Theta.Width.root_mem ha hz).1)
    (Theta.Width.root_mem ha hz).2 2
  have hc : 32*a₀^6*Theta.change a₀ ≤ 1 :=
    (((ha.const (f:=32) (by norm_num) (by norm_num)).mul (ha.self.pow 6)).mul
      (ha.power (-1998))).le_one (by decide)
  rw [he,abs_mul,abs_mul,abs_of_pos (by positivity : 0 < 4*a₀^2),
    abs_of_nonneg (sq_nonneg (Theta.root a₀ z₀)),← one_div,le_div_iff₀ (by positivity)]
  have ht : |z₀| ≤ Theta.change a₀ := abs_le.mpr hz
  refine le_trans ?_ hc
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_left ht (by positivity)) hk (sq_nonneg _)
      (mul_nonneg (by positivity) (Theta.Width.change_pos ha).le))
      (by positivity : 0 ≤ 2*a₀^2)).trans_eq (by ring)

include h in
theorem Window.great : 134400000 ≤ (c:ℝ) := by
  have hm := (show Big mega from le_rfl).base
  exact le_trans (by nlinarith : 134400000 ≤ mega^2) h.large

end Track
end Plaquette
