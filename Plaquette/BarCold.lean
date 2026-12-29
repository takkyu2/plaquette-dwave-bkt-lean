module

public import Plaquette.BarState
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Exact electron number at fixed positive temperature, finite-volume power bounds and thermodynamic stiffness. -/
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

variable {D₀ : ℕ} {ρ : ℝ} {j₀ : ℕ → ℕ}

def Cold (D₀ c : ℕ) (G : Cell (Orb r m) (Inside r m q) (Channel m q)) (β g : ℝ) :=
  0 < slow c ∧ 0 < faster c ∧ faster c < 1/4 ∧
  (∀ᶠ n in atTop, ∀ k, Range n r m k → Physical D₀ c G β g n k) ∧
  ∀ ρ : ℝ, 0.56 ≤ ρ → ρ ≤ 0.94 → ∀ j : ℕ → ℕ, Tendsto (filling r m j) atTop (𝓝 ρ) →
    (∀ᶠ n in atTop, Physical D₀ c G β g n (j n)) ∧
    ∀ i, 0 < liminf (fun n => stiffness G n (some (j n)) β i) atTop

def Detail (c : ℕ) (G : Cell (Orb r m) (Inside r m q) (Channel m q))
    (l : Local.Levels) (U d g lam β : ℝ) :=
  ∀ t : ℝ, 0 < t → t ≤ 1/100000 →
    ∀ᶠ n in atTop, ∀ k, Range n r m k → Gauge c G l U d g lam β t n k

theorem Cold.of_detail (hc : mega^2 ≤ (c:ℝ)) (hg : 0 < g) (hD : Reached D₀ r m)
    (hd : Detail c G l U d g lam β) : Cold D₀ c G β g := by
  have hp : (0:ℝ) < c := (sq_pos_of_pos (Big.pos (show Big mega from le_rfl))).trans_le hc
  obtain ⟨ha,hb⟩ := faster_range hc
  have hv : ∀ᶠ n in atTop, ∀ k, Range n r m k → Physical D₀ c G β g n k := by
    filter_upwards [hd (1/100000) (by norm_num) le_rfl] with n hn k hk
    exact (hn k hk).physical hk hD
  refine ⟨by unfold slow;positivity,ha,hb,hv,?_⟩
  intro ρ hρ hρ' j hj
  have hi : ∀ᶠ n in atTop, Physical D₀ c G β g n (j n) := by
    filter_upwards [band hρ hρ' hj,hv] with n hn ht using ht _ hn
  refine ⟨hi,fun i => ?_⟩
  have hu := isBoundedUnder_of_eventually_le (f:=atTop)
    (u:=fun n => stiffness G n (some (j n)) β i) (hi.mono fun n hn => (hn.2.1 i).2)
  exact lt_of_lt_of_le (by positivity : (0:ℝ) < c*g^2)
    (le_liminf_of_le hu.isCoboundedUnder_ge (hi.mono fun n hn => (hn.2.1 i).1))

end Tide

end Track
end Plaquette
