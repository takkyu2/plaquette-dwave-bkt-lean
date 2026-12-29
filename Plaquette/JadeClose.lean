module

public import Plaquette.JadeFar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A lower bound at short distances by real positivity and two remote correlations. -/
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

theorem away {x y : Site n} (hd : 13440000 ≤ R (x-y)) : x ≠ y := by
  rintro rfl
  rw [sub_self,R_zero] at hd
  omega

theorem short_gain (hk : 0 < K) (x y : Site n) : 1 ≤ gain K x y := by
  have hh := (div_nonneg (Real.log_nonneg (show (1:ℝ) ≤ 1+R (x-y) by simp))
    (by norm_num : (0:ℝ) ≤ 8)).trans (Height.resistance_lower x y)
  exact Real.one_le_exp_iff.mpr (div_nonneg hh (by positivity))

namespace Window
include h
variable {t : ℝ} (hc : Compared (hub P r m q) P.β (scaleD P) K t n)
  (hk : (c:ℝ) ≤ K)
include hc hk

theorem near_far (hd : 13440000 ≤ R (x-y)) (hu : R (x-y) ≤ 40320000) (i j : Copy m) :
    88/100 * scaleD P ≤ corr (hub P r m q) none P.β (corner r i) (corner r j) x y := by
  have hp := scaleD_pos h.ok
  have ha := gain_tiny h.large hk hu
  have he := (hc.2 x y hd i j).1
  rw [← mul_le_mul_iff_right₀ (gain_pos K x y)]
  refine le_trans ?_ he
  refine le_trans (mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ 88/100 * scaleD P)) ?_
  linarith

theorem near_pair (hn : 53760000 ≤ n) (hx : x ≠ y) (hd : R (x-y) ≤ 13440000)
    (i j : Copy m) :
    let s := corr (hub P r m q) none P.β (corner r i) (corner r j) x y
    52/100 * scaleD P ≤ s ∧ s ≤ scaleD P := by
  obtain ⟨u,hx',hx'',hy',hy''⟩ := distant hn hd
  let k : Copy m := (false,0)
  obtain ⟨hb,ht⟩ := h.triangle hx (away hx') (away hy') i j k
  refine ⟨?_,hb⟩
  linarith only [ht,h.near_far hc hk hx' hx'' i k,h.near_far hc hk hy' hy'' j k]

end Window

end Track
end Plaquette
