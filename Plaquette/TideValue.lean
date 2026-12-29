module

public import Plaquette.TideCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Separate shape-independent constants, the radial pressure and the chemical energy shift. -/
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

def bulk (P : Tuning) (σ : ℝ) (n r m : ℕ) := Real.log (Rain.dim n r m) +
  nodes n r * (2*pop (Label m)*gain P.jxy σ - Real.log (Fintype.card (Room (Label m))) +
    P.β * localEnergy P (Label m))

include h
theorem log_common (n : ℕ) :
    Real.log (common h.length P n m q) = Real.log (Rain.dim n r m) +
      nodes n r * (Real.log (P.singleZ (Label m)) - Real.log (Fintype.card (Room (Label m))) +
        P.β * localEnergy P (Label m)) -
      links n r * Real.log (oneEdge P (Label m) (ShiftSet q)) := by
  have hv := node_pos P (Label m)
  have he := Vapor.edge_pos h.ok
  have hd : 0 < Rain.dim n r m := by unfold Rain.dim;positivity
  rw [Rain.expanded,Rain.volume,Real.log_mul hd.ne' (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_inv,
    Real.log_inv,oneNode,Real.log_mul (P.normalize_pos _).ne' (Real.exp_pos _).ne',
    Real.log_exp,Tuning.normalize,Real.log_div (by positivity) (P.singleZ_pos _).ne',
    nodes,links]
  ring

theorem bulk_error (hg : P.g ≤ Hydro.cap (Label m)) (n : ℕ) :
    |Real.log (weight P n r m q) - bulk P σ n r m| ≤
      nodes n r * (budget c r q + Hydro.tax (pop (Label m))) := by
  have hv := nodes_pos n r
  have hp := mul_le_mul_of_nonneg_left (Hydro.price h.ok hg) hv.le
  have he := mul_le_mul_of_nonneg_left (connect h) (links_nn n r)
  rw [← abs_of_nonneg hv.le,← abs_mul] at hp
  rw [← abs_of_nonneg (links_nn n r),← abs_mul] at he
  have hx := extensive h n
  rw [log_common h] at hx
  rw [abs_of_pos hv] at hp
  rw [abs_of_nonneg (links_nn n r)] at he
  rw [bulk,abs_le]
  constructor <;> linarith only [(abs_le.mp hx).1,(abs_le.mp hx).2,
    (abs_le.mp hp).1,(abs_le.mp hp).2,(abs_le.mp he).1,(abs_le.mp he).2,fare n c r q]

end Tide

end Track
end Plaquette
