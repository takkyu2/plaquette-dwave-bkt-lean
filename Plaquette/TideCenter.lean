module

public import Plaquette.TideScale
public import Plaquette.RainStage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The retained zero-winding trace is positive and comparable to the physical partition function. -/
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

namespace Tide
open Angular


open Cellar.Wire.Vapor
variable {s s' : ℝ}

def zero (P : Tuning) (n r m q : ℕ) := Rain.cut P q (1:Rain.InsertOp n r m) 0
def bottom (p : ℝ) := least p / 2
def top (p : ℝ) := 2*grant p

theorem down (p : ℝ) : 0 < bottom p := half_pos (Real.exp_pos _)
theorem up (p : ℝ) : 0 < top p := mul_pos (by norm_num) (grant_pos _)

theorem bare_offset (r m q : ℕ) (U d g lam μ ν β : ℝ) :
    Harmonic.bare (Square.model r m q U d g lam μ) β =
      Harmonic.bare (Square.model r m q U d g lam ν) β := rfl

theorem fixed (P : Tuning) (σ s : ℝ) (r m q : ℕ) :
    expense (vary P σ s) r m q = expense P r m q :=
  bare_offset r m q P.U P.d P.g P.lam (chemical (vary P σ s)) (chemical P) P.β

include h in
theorem central (hs : Odd.prefactor (expense P r m q)*Veil.loss n ≤ 1/2) :
    bottom (expense P r m q) * weight P n r m q ≤ zero P n r m q ∧
    zero P n r m q ≤ top (expense P r m q) * weight P n r m q := by
  let G := hub P r m q
  let p := expense P r m q
  let u := emptyW G none P.β n 0
  have hu : 0 < u := center_pos G _ P.β (Odd.grand n r m) h.e.le
  have hv : least p ≤ u := center_bound G _ P.β (Odd.grand n r m) h.e.le
  have hw : u ≤ grant p := by
    refine (le_abs_self _).trans ((empty_tail G none P.β (Odd.grand n r m) h.e.le 0).trans ?_)
    simp [p,expense,G,Harmonic.size]
  have hx : placed G none P.β (1:Rain.InsertOp n r m) 0 :=
    fun j hj i => source_free G none P.β (Odd.grand n r m) hj (Flux.chart i)
  have hh : |u/u-zero P n r m q / weight P n r m q / u| ≤ 1/2 :=
    le_trans (Odd.cut_ratio h.ok.matchL h.lamp h.ok.setting.inside h.ok.positive
      (le_min_iff.mp h.cutoff).2 h.e.le h.ok.upper n 0 1 Odd.test_id 0 hx) hs
  rw [div_self hu.ne',abs_le] at hh
  have ha : 1/2 ≤ zero P n r m q / weight P n r m q / u := by linarith
  have hb : zero P n r m q / weight P n r m q / u ≤ 2 := by linarith
  rw [le_div_iff₀ hu,le_div_iff₀ (pos ..)] at ha
  rw [div_le_iff₀ hu,div_le_iff₀ (pos ..)] at hb
  exact ⟨le_trans (mul_le_mul_of_nonneg_right (show bottom p ≤ 1/2*u by
    unfold bottom;linarith) (pos ..).le) ha,
    hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw (by norm_num)) (pos ..).le)⟩

end Tide

end Track
end Plaquette
