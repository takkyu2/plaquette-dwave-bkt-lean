module

public import Plaquette.PanEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Parameter-independent bounds on both the electronic amplitude and the ratio between width and leading coupling. -/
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

open Local

theorem overlap_top (hl : Matches l U d) : m0 l ≤ 1 := by
  have hs : (5:ℝ)/2 ≤ Real.sqrt (4 * sLen l) := by
    apply Real.le_sqrt_of_sq_le
    unfold sLen ns
    nlinarith [sq_nonneg l.a,sq_nonneg l.c]
  have hb : (4:ℝ) ≤ Real.sqrt (4 * bLen l) := by
    apply Real.le_sqrt_of_sq_le
    unfold bLen nb
    nlinarith [sq_nonneg l.p,sq_nonneg l.r]
  have hh := mul_le_mul hs hb (by norm_num) (Real.sqrt_nonneg _)
  obtain ⟨_,hU,_,_⟩ := (Local.box_eq _ _).mp hl.parameters
  obtain ⟨_,hx,_,hy⟩ := hl.elementary
  rw [m0,div_le_iff₀ (by linarith),hl.amp_eq]
  linarith

include h in
theorem Window.max_weight : scaleD P ≤ 1/4 := by
  have hh := mul_le_mul (overlap_top h.ok.matchL) h.ok.setting.lt.le
    (show 0 ≤ P.r by linarith [h.ok.setting.radial]) zero_le_one
  rw [scaleD]
  have hv := ampD_min h.ok.matchL h.ok.setting
  unfold ampD at *
  nlinarith

theorem corrected_range (ha : Big a₀) (hz : z₀ ∈ Theta.interval a₀) :
    1999/1000 * a₀^2 ≤ Theta.root a₀ z₀ ^ 2 ∧
    Theta.root a₀ z₀ ^ 2 ≤ 2001/1000 * a₀^2 := by
  have hb : 100000*a₀^2 * Theta.change a₀ ≤ 1 :=
    (((ha.const (f:=100000) (by norm_num) (by norm_num)).mul (ha.self.pow 2)).mul
      (ha.power (-1998))).le_one (by decide)
  have h₁ := mul_le_mul_of_nonneg_left hz.1 (sq_nonneg a₀)
  have h₂ := mul_le_mul_of_nonneg_left hz.2 (sq_nonneg a₀)
  have hd : 0 < Theta.target a₀ - z₀ :=
    (Theta.Width.low_pos ha).trans_le (Theta.Width.limits ha hz).1
  have hk : a₀^2 * Theta.target a₀ = 1/4 := by
    rw [Theta.target]
    have := ha.pos
    field_simp
  rw [Theta.Width.square ha hz,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor <;> linarith only [hk,h₁,h₂,hb]

end Track
end Plaquette
