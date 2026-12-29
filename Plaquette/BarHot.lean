module

public import Plaquette.BarCold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! At high temperature in the same sector the pair correlations decay exponentially and the stiffness vanishes. -/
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

variable {b₀ : Bool} {u₀ : Winding} {K L : ℝ}

variable {X : Matter n r m} {T D : ℝ} {o : Winding}

open River
variable (hk : Range n r m k) (hb : Bridge P n r m q k)
  {G : Cell (Orb r m) (Inside r m q) (Channel m q)} {a₁ : ℝ}
  (ha : Bank.Offset G (hub P r m q) a₁)

open Horizon PairLimit
variable {α u₁ z₁ t₁ : ℝ} (h₁ : 0 < t₁) (h₂ : t₁ ≤ 1/100000)
  (he : River.allowance (expense P r m q) (2*bound c) n ≤ t₁)
  (hK : (c:ℝ) ≤ K) (hM : K ≤ bound c)
  (hc : Compared (hub P r m q) P.β (scaleD P) K t₁ n)

def Hot (G : Cell (Orb r m) (Inside r m q) (Channel m q)) (β : ℝ) :=
  ∀ ρ : ℝ, 0.56 ≤ ρ → ρ ≤ 0.94 → ∀ j : ℕ → ℕ, Tendsto (filling r m j) atTop (𝓝 ρ) →
    (∀ᶠ n in atTop, ∀ x y : Site n,
      (∀ i l, |corr G (some (j n)) β (corner r i) (corner r l) x y| ≤ 96*(1/2:ℝ)^R (y-x)) ∧
      |avgCorr G (corner r) (some (j n)) β x y| ≤ 96*(1/2:ℝ)^R (y-x)) ∧
    ∀ i, Tendsto (fun n => stiffness G n (some (j n)) β i) atTop (𝓝 0)

open Net in
theorem hot (hβ : 0 < β) (hv : β*Plaquette.budget G ≤ 1/1048576) : Hot G β := by
  intro ρ hl hu j hj
  have hs := band hl hu hj
  constructor
  · filter_upwards [hs] with n hn x y
    have hk := Bank.charge_ok hn.ok
    exact ⟨fun i l => exponential_bound G hk hβ.le hv _ _ _ _,
      avg_exponential G (corner r) hk hβ.le hv x y⟩
  intro i
  rw [tendsto_zero_iff_abs_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (residual_zero β)
    (Eventually.of_forall fun n => abs_nonneg _)
    (hs.mono fun n hn => stiffness_bound G (Bank.charge_ok hn.ok) hβ hv i)

end Tide

end Track
end Plaquette
