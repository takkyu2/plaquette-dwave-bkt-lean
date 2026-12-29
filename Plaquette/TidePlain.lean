module

public import Plaquette.TideCenter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Uniform pressure approximation for the positive unnormalized zero sector. -/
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

structure Large (p : ℝ) (n r m : ℕ) : Prop where
  error : Odd.prefactor p * Veil.loss n ≤ 1/2
  low : -Real.log (bottom p) ≤ size n r m/10000
  high : Real.log (top p) ≤ size n r m/10000

theorem grows (r m : ℕ) : Tendsto (fun n => size n r m) atTop atTop := by
  have ht : Tendsto (fun n => (Plaquette.side n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 4)
  simp only [size,nodes_eq]
  exact (((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp ht).atTop_mul_const
    (by positivity : 0 < 2*(r:ℝ)+1)).atTop_mul_const (pop_pos _)

theorem large (p : ℝ) (r m : ℕ) : ∀ᶠ n in atTop, Large p n r m := by
  have he := Veil.vanishes.const_mul (Odd.prefactor p)
  rw [mul_zero] at he
  have hh := (grows r m).atTop_div_const (by norm_num : (0:ℝ)<10000)
  filter_upwards [he.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    hh.eventually (eventually_ge_atTop (-Real.log (bottom p))),
    hh.eventually (eventually_ge_atTop (Real.log (top p)))] with n h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

include h
theorem valid_zero (hn : Large (expense P r m q) n r m) : 0 < zero P n r m q :=
  (mul_pos (down _) (pos ..)).trans_le (central h hn.error).1

theorem fit (hg : P.g ≤ Hydro.cap (Label m)) (ht : Thick c r m q)
    (hn : Large (expense P r m q) n r m) :
    |Real.log (zero P n r m q) - bulk P σ n r m| ≤ size n r m/5000 := by
  obtain ⟨hl,hu⟩ := central h hn.error
  have ha := Real.log_le_log (mul_pos (down _) (pos ..)) hl
  have hb := Real.log_le_log (valid_zero h hn) hu
  rw [Real.log_mul (down _).ne' (pos ..).ne'] at ha
  rw [Real.log_mul (up _).ne' (pos ..).ne'] at hb
  obtain ⟨hp,hq⟩ := abs_le.mp (thin h hg ht n)
  exact abs_le.mpr ⟨by linarith [hn.low],by linarith [hn.high]⟩

end Tide

end Track
end Plaquette
