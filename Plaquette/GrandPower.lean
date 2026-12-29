module

public import Plaquette.GrandResponse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Uniform positive upper and lower exponents and the averaged pair operator. -/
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

def slower (r m q : ℕ) := Square.exponent (fixedCost r m q 2)
def faster (c : ℕ) := (1344000:ℝ)/c

theorem slower_pos (r m q : ℕ) : 0 < slower r m q :=
  Square.exp_pos (fixed_nonneg _ _ _ (by norm_num))

theorem faster_range (hc : mega^2 ≤ (c:ℝ)) : 0 < faster c ∧ faster c < 1/4 := by
  have hh : Big mega := le_rfl
  have ht : (10:ℝ)^80 ≤ c := by convert (pow_le_pow_left₀ (by norm_num) hh.base 2).trans hc using 1;norm_num
  have hu : (0:ℝ) < c := by linarith
  rw [faster]
  exact ⟨by positivity,(div_lt_iff₀ hu).mpr (by linarith)⟩

theorem average_above {G : Cell (Orb r m) (Inside r m q) (Channel m q)} {D : ℝ}
    (hl : ∀ i j, D ≤ corr G none β (corner r i) (corner r j) x y) :
    D ≤ avgCorr G (corner r) none β x y := by
  rw [avgCorr_eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sum_le_sum (fun i _ => sum_le_sum fun j _ => hl i j)) (sq_nonneg _))
  have hc : 0 < (Fintype.card (Copy m) : ℝ) := by rw [card_copy]; positivity
  simp only [sum_const,card_univ,nsmul_eq_mul]
  apply le_of_eq
  field_simp

namespace Window
include h
theorem rate_le : Seed.Coat.exponent (width P c) ≤ faster c := by
  have ht := (width_range h.large h.ok.setting h.lambda h.lambda').2.2
  have hu := (size_range h.ok.setting h.lambda h.lambda').1
  have hv : (0:ℝ) < c := lt_of_lt_of_le (sq_pos_of_pos (Big.pos (show Big mega from le_rfl))) h.large
  have := h.rate.pos
  rw [Seed.Coat.exponent,faster,div_le_div_iff₀ (by positivity) hv,ht]
  nlinarith only [le_mul_of_one_le_right hv.le hu]

theorem pref_pos : 0 < pref P c r m q :=
  Seed.Coat.amplitude_pos _ _ (scaleD_pos h.ok)

theorem all_upper (x y : Site n) (i j : Copy m) :
    |corr (hub P r m q) none P.β (corner r i) (corner r j) x y| ≤
      (1+(R (x-y):ℝ))^(-slower r m q) := by
  rw [Height.reverse_dist]
  exact strong_upper h.ok.matchL h.e.le r m q P.g P.lam (chemical P)
    (window_cost h.ok.matchL r m q h.lamp h.ok.setting.inside h.ok.positive
      h.weak h.e.le h.ok.upper) _ _ x y

theorem lower (D : ℕ) (hd : 13440000 ≤ D) :
    ∀ᶠ n in atTop, ∀ (x y : Site n) (i j : Copy m), R (x-y)=D →
      pref P c r m q * (1+(D:ℝ))^(-faster c) ≤
        corr (hub P r m q) none P.β (corner r i) (corner r j) x y := by
  filter_upwards [h.shell D hd] with n hn
  intro x y i j he
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (by simp : (1:ℝ) ≤ 1+D) (neg_le_neg h.rate_le)) h.pref_pos.le).trans (hn.2 x y i j he).1.le

end Window

end Track
end Plaquette
