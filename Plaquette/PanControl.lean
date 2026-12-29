module

public import Plaquette.PanError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The same real width controls the joint winding distribution and every pair numerator. -/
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

def AllAt (P : Tuning) (c r m q n : ℕ) (A : Errors n) (L ε z : ℝ) :=
  Shared P c r m q n A L ∧ 0 ≤ ε ∧ z ∈ Theta.interval (width P c) ∧
    ∃ j, (∀ u, Horizon.near n (twice u) → Coarse.Background.shortBand n j u) ∧
      Check (width P c) ε j (packet A) z (exactSum (width P c))

def index (P : Tuning) (c : ℕ) (z : ℝ) := Theta.root (width P c) z ^ 2
def bound (c : ℕ) : ℝ := 4000 * (c:ℝ)
def MassControl (P : Tuning) (r m q n : ℕ) (M K ε : ℝ) :=
  Horizon.Close (expense P r m q) M 1 (5*ε) K (0:Site n) 0
    (closedRatio (hub P r m q) none P.β n) ∧
  ∀ x y : Site n, 13440000 ≤ R (x-y) → ∀ i j, Horizon.Close (expense P r m q) M
    (scaleD P) (1/10) K x y
    (pairRatio (hub P r m q) none P.β (corner r i) (corner r j) x y)

namespace Window
include h
theorem all_at (he : 0 ≤ ε) (ht : Tune n (width P c) ε) :
    ∃ A L z, AllAt P c r m q n A L ε z := by
  obtain ⟨A,L,hA⟩ := h.shared n
  obtain ⟨j,hj,hc⟩ := ht
  have hp := packet_fair hA.1 h.rate
  obtain ⟨z,hz,hh⟩ := hc _ hp.1 hp.2.1 hp.2.2.1
  exact ⟨A,L,z,hA,he,hz,j,hj,hh⟩

theorem natural_range (hz : z₀ ∈ Theta.interval (width P c)) :
    (c:ℝ) ≤ index P c z₀ ∧ index P c z₀ ≤ bound c ∧ 1344000 ≤ index P c z₀ := by
  have ha := h.rate
  have ht := Theta.Width.root_mem ha hz
  obtain ⟨hl,hu⟩ := size_range h.ok.setting h.lambda h.lambda'
  have hh := (width_range h.large h.ok.setting h.lambda h.lambda').2.2
  have hk := pow_le_pow_left₀ ha.pos.le ht.1 2
  have hv := pow_le_pow_left₀ (ha.pos.le.trans ht.1) ht.2 2
  unfold index bound
  have hs : 1344000 ≤ width P c^2 := by nlinarith [ha.base]
  refine ⟨?_,?_,hs.trans hk⟩
  · rw [hh] at hk
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) hl).trans hk
  rw [mul_pow,hh] at hv
  linarith only [hv,mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg c : (0:ℝ) ≤ c)]

end Window

end Track
end Plaquette
