module

public import Plaquette.TidePlain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A strict secant test bracketing the target physical electron count, including the two endpoints. -/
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

variable {k : ℕ} (hg : P.g ≤ Hydro.cap (Label m)) (ht : Thick c r m q)
  (hn : Large (expense P r m q) n r m)

theorem Large.shift (hh : Large (expense P r m q) n r m) (σ x : ℝ) :
    Large (expense (vary P σ x) r m q) n r m := by
  rw [fixed]
  exact hh

def Range (n r m k : ℕ) :=
  4.46*size n r m ≤ (k:ℝ) ∧ (k:ℝ) ≤ 7.54*size n r m

def values (P : Tuning) (σ : ℝ) (n r m q k : ℕ) (x : ℝ) :=
  Real.log (zero (vary P σ x) n r m q) - k*slope P*x

include h hg ht hn in
theorem secant {x y : ℝ} (hx : |x| ≤ 201/500) (hy : |y| ≤ 201/500)
    (hU : size n r m/5000 ≤ (y-x) * (size n r m*(6+2*(x+y))-(k:ℝ))) :
    values P σ n r m q k x < values P σ n r m q k y := by
  obtain ⟨_,ha⟩ := abs_le.mp (fit (Rain.shifted h hx) hg ht (hn.shift σ x))
  obtain ⟨hb,_⟩ := abs_le.mp (fit (Rain.shifted h hy) hg ht (hn.shift σ y))
  have hl := size_pos n r m
  have hs := slope_ge h
  have hu := mul_le_mul (show (19:ℝ) ≤ slope P from hs) hU (by positivity) (by linarith)
  rw [values,values]
  linarith only [ha,hb,hl,hu,move P σ x y n r m]

include h hg ht hn in
theorem ends (hk : Range n r m k) :
    values P σ n r m q k (-0.390) < values P σ n r m q k (-0.400) ∧
    values P σ n r m q k 0.390 < values P σ n r m q k 0.400 := by
  constructor
  · apply secant h hg ht hn (by norm_num) (by norm_num)
    linarith [hk.1,size_pos n r m]
  apply secant h hg ht hn (by norm_num) (by norm_num)
  linarith [hk.2,size_pos n r m]

end Tide

end Track
end Plaquette
