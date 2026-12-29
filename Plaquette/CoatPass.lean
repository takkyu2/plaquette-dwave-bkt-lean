module

public import Plaquette.CoatFloor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A fixed-distance estimate permits an additive vanishing error in the winding sectors, e.g. from deleting large odd components. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seed
open scoped Classical
open Matrix Finset Test Polymer Coarse
open Height hiding flat
variable {n j k : ℕ} {X Y : Label n} {o x y : Site n} {s h b p q r : ℝ}
    {I J : Flow n} {ψ φ : Face n} {m : Site n → ℤ}

namespace Coat
open Pool Coarse.Choices Harmonic Filter Topology
variable {a z t l d ε : ℝ} {i N M : ℕ} {w : Winding} {π₀ : Picture n}

variable {F H : Errors n} {G : ℤ → ℝ} {A B : Part n} {u v b c : Current n}

open PairLimit
variable {D : ℕ} {K : ℝ} {X₀ : ℕ → Winding → ℝ}

def tally (w : Winding) : ℝ := ∑ i, (|(w i:ℝ)|+1)^2
def exponent (a : ℝ) := 2688000/(2*a^2)
def reward (a K : ℝ) (w : Winding) (D : ℕ) :=
  floorPrice (K/4) (a^2) 2688000 (tally w) D

theorem reward_pos (a : ℝ) (hK : 0 < K) (w : Winding) (D : ℕ) : 0 < reward a K w D :=
  floor_pos _ _ (Nat.cast_nonneg _) (by positivity)

theorem energy_le (h : R (x-y) ≤ D) (w : Winding) :
    energy x y w ≤ tally w + 2688000*Real.log (1+(D:ℝ)) := by
  rw [energy,Height.field_cost,add_comm]
  refine add_le_add (sum_le_sum fun i _ => ?_) ((resistance_upper x y).trans ?_)
  · exact sq_le_sq.mpr ((drift_le i x y w).trans (le_abs_self _))
  gcongr

def LiftsAt (a K : ℝ) (D : ℕ) (X : ℕ → Winding → ℝ) :=
  ∀ (w : Winding) (ε : ℝ), 0 < ε → ∀ᶠ n in atTop,
    ∃ (x y : Site n) (F H : Errors n) (c : ℝ),
      (x=y ∨ 13440000 ≤ R (x-y)) ∧ R (x-y) ≤ D ∧ Fair a x y F H ∧
      3/4 ≤ c * exactSum a F 0 0 0 ∧
      |X n (twice w) - K * (c * exactSum a H x y w)| ≤ ε

theorem LiftsAt.edge (h : LiftsAt a K D X₀) (ha : Big a) (hK : 0 < K) (w : Winding) :
    ∀ᶠ n in atTop, reward a K w D ≤ X₀ n (twice w) := by
  filter_upwards [eventually_goes ha w,h w _ (reward_pos a hK w D)]
    with n hg hn
  obtain ⟨x,y,F,H,c,hxy,hd,hf,hc,he⟩ := hn
  have h₁ := mul_le_mul_of_nonneg_left (hg.lower ha hxy hf hc) hK.le
  have h₂ : reward a K w D ≤ K/4 * chargeFloor a x y w :=
    PairLimit.price (Nat.cast_nonneg _) (sq_pos_of_pos ha.pos) (by positivity) (energy_le hd w)
  linarith only [h₁,h₂,(abs_le.mp he).1]

theorem LiftsAt.covers (h : LiftsAt a K D X₀) (ha : Big a) (hK : 0 < K) (w : Winding) :
    Covers X₀ w (reward a K w D) :=
  ⟨fun j => (h.edge ha hK j).mono (fun _ => (reward_pos _ hK _ _).le.trans),
    h.edge ha hK w⟩

end Coat

end Seed
end Plaquette
