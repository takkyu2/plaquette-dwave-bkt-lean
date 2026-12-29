module

public import Plaquette.RiverPay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Return to the same untilted Hamiltonian for each integer sector. -/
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

include hk hb ha in
theorem switched (hx : Sample X) (w : Winding) (hw : Horizon.near n w) :
    |Bank.quotient G P.β (some k) X w -
      Bank.quotient (hub P r m q) P.β none X w| ≤ 1/Brook.scale n^4 := by
  rw [← ha.same P.β X w hk.ok]
  exact hb X hx w hw

include ha in
theorem crude : bare G P.β = expense P r m q := by
  simp only [expense,bare,Plaquette.budget,ha.2.2.1]

include hk hb ha h
theorem closed : Paired (expense P r m q) n
    (closedRatio G (some k) P.β n) (closedRatio (hub P r m q) none P.β n) := by
  have hv := Bank.charge_ok hk.ok
  have hf := closed_ratio_tail G _ P.β hv h.e.le
  rw [crude ha] at hf
  refine paired hf (closed_ratio_tail _ _ _ (Odd.grand n r m) h.e.le) ?_
  intro w hw
  simpa only [Bank.at_unit _ _ w _ hv,Bank.at_unit _ _ w _ (Odd.grand n r m)] using
    switched hk hb ha (X:=(1:Matter n r m)) (Or.inl rfl) w hw

theorem paired_obs (i j : Copy m) (hxy : Sample (observable (corner r i) (corner r j) x y)) :
    Paired (expense P r m q) n (pairRatio G (some k) P.β (corner r i) (corner r j) x y)
      (pairRatio (hub P r m q) none P.β (corner r i) (corner r j) x y) := by
  have hv := Bank.charge_ok hk.ok
  have hf := pair_ratio_tail G _ P.β hv h.e.le (corner r i) (corner r j) x y
  rw [crude ha] at hf
  refine paired hf (pair_ratio_tail _ _ _ (Odd.grand n r m) h.e.le _ _ _ _) ?_
  intro w hw
  simpa only [Bank.at_pair _ _ w _ hv,Bank.at_pair _ _ w _ (Odd.grand n r m)] using
    switched hk hb ha hxy w hw

end Tide

end Track
end Plaquette
