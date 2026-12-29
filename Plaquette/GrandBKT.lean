module

public import Plaquette.GrandModel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Repulsive square Hubbard superfluidity at a fixed positive temperature. No microscopic parameter depends on volume. -/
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

theorem suitable : ∀ᶠ c : ℕ in atTop, mega^2 ≤ (c:ℝ) := by
  obtain ⟨C,hC⟩ := exists_nat_gt (mega^2)
  filter_upwards [eventually_ge_atTop C] with c hc
  exact hC.le.trans (by exact_mod_cast hc)

/-- Four times the number of positive offsets equals the number of segments times C. -/
theorem lengths (hc : mega^2 ≤ (c:ℝ)) :
    ∀ᶠ r in atTop, ∀ q, 4*q = (r+1)*c → ∀ᶠ m in atTop, Applies c r m q := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (Cable.lengths (capacity_big hc))
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 2] with r hr h₂
  intro q hq
  filter_upwards [provisions hc r q] with m hm
  obtain ⟨B⟩ := hm
  exact B.applies hc h₂ (hN _ (hr.trans (Nat.le_succ _))) hq

end Track

namespace Square
open Filter Topology

/-- N = 4(k+1), Q = 2(k+1)C, M = 2(m+1), and all sufficiently large integers at each stage.
The coupling, temperature and thermodynamic quantifiers are in Track.Applies and Track.BKT. -/
theorem grand_bkt :
    ∀ᶠ c : ℕ in atTop, ∀ᶠ k : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
      Track.Applies c (4*k+3) m ((k+1)*c) := by
  filter_upwards [Track.suitable] with c hc
  obtain ⟨R,hR⟩ := eventually_atTop.mp (Track.lengths hc)
  filter_upwards [eventually_ge_atTop R] with k hk
  exact hR (4*k+3) (by omega) ((k+1)*c) (by ring)

end Square
end Plaquette
