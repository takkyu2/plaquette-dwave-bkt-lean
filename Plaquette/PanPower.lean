module

public import Plaquette.PanEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Explicit exponents and absolute prefactors independent of the label count, coupling, and temperature. -/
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

def slow (c : ℕ) : ℝ := 1/(64000*c)

theorem scaled (hc : (0:ℝ) < c) (hl : (c:ℝ) ≤ K) (hu : K ≤ bound c) (x y : Site n) :
    (1+(R (x-y):ℝ))^(-faster c) ≤ (gain K x y)⁻¹ ∧
    (gain K x y)⁻¹ ≤ (1+(R (x-y):ℝ))^(-slow c) := by
  have ht : 0 < 1+(R (x-y):ℝ) := by positivity
  have hp := hc.trans_le hl
  have hv := Real.log_nonneg (show (1:ℝ) ≤ 1+R (x-y) by simp)
  have h₁ := Height.resistance_upper x y
  have h₂ := Height.resistance_lower x y
  rw [Horizon.gain,← Real.exp_neg,Real.rpow_def_of_pos ht,Real.rpow_def_of_pos ht,
    Real.exp_le_exp,Real.exp_le_exp,mul_neg,mul_neg,neg_le_neg_iff,neg_le_neg_iff]
  constructor
  · refine (div_le_div_of_nonneg_right h₁ (by positivity : 0 ≤ 2*K)).trans ?_
    rw [faster,show Real.log (1+(R (x-y):ℝ))*(1344000/c)=
      2688000*Real.log (1+(R (x-y):ℝ))/(2*c) by ring]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  unfold bound at hu
  rw [slow,show Real.log (1+(R (x-y):ℝ))*(1/(64000*c))=
    Real.log (1+(R (x-y):ℝ))/8/(2*(4000*c)) by ring]
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity : 0 < 2*K)
    (by linarith)).trans (div_le_div_of_nonneg_right h₂ (by positivity))

theorem clean (hc : (0:ℝ) < c) (hl : (c:ℝ) ≤ K) (hu : K ≤ bound c) (x y : Site n)
    (hm : 1/144 < α) (hn : α ≤ 1/4) {s : ℝ}
    (hs : 89/100*α ≤ gain K x y * s ∧ gain K x y * s ≤ 111/100*α) :
    1/200 * (1+(R (x-y):ℝ))^(-faster c) ≤ s ∧
      s ≤ 1/3 * (1+(R (x-y):ℝ))^(-slow c) := by
  obtain ⟨ha,hb⟩ := scaled hc hl hu x y
  have hp := gain_pos K x y
  constructor
  · refine (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 1/200)).trans ?_
    rw [← div_eq_mul_inv,div_le_iff₀ hp];linarith [hs.1]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 1/3))
  rw [← div_eq_mul_inv,le_div_iff₀ hp];linarith [hs.2]

end Track
end Plaquette
