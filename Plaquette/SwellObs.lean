module

public import Plaquette.SwellRatio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Both physical observables after restoring the signed tails and dividing by the zero-twist partition function. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Horizon
open Filter Topology Harmonic Test Height Coarse.Background
open Coarse hiding square
variable {n d m k : ℕ} {u w : Winding} {U V ε a z : ℝ}

open PairLimit Coarse.Choices
variable {K M p α b t L : ℝ} {x y : Site n} {i : Bool}

open Flux
variable {P I B : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype B]
  {g : Cell P I B} {β : ℝ} {l : Option ℕ} {u₀ v₀ : Fin 4 → P}

theorem Ready.stiff (h : Ready p M α ε t n) (ht : 0 < t) (hu : t ≤ 1/2)
    (hK : 1344000 ≤ K) (hc : Close p M 1 (5*ε) K (0:Site n) 0 (closedRatio g l β n))
    (hk : valid (Mode n P) l) (hβ : 0 < β) (i : Bool) :
    |β * stiffness g n l β i - variance K| ≤ 4*t*variance K := by
  have hp : 0 < K := by linarith
  have h₁ := relative ht.le (theta_sq hK) h.free h.count (hc.plain hp (closed_sum g l β hk))
  have h₂ := relative ht.le (response_big hK) h.free (h.second i)
    (hc.weighted hp (response_sum g l β hk hβ i))
  exact divide_response hu (theta_sq hK) (variance_pos hp) h₁ h₂ (by ring)

theorem Ready.pair (h : Ready p M α ε t n) (ht : 0 < t) (hu : t ≤ 1/1000)
    (hK : 1344000 ≤ K) (ha : 0 < α)
    (hc : Close p M 1 (5*ε) K (0:Site n) 0 (closedRatio g l β n))
    (hb : Close p M α (1/10) K x y (pairRatio g l β u₀ v₀ x y))
    (hk : valid (Mode n P) l) :
    89/100 * α ≤ gain K x y * corr g l β u₀ v₀ x y ∧
      gain K x y * corr g l β u₀ v₀ x y ≤ 111/100 * α := by
  have hp : 0 < K := by linarith
  have h₁ := relative ht.le (theta_sq hK) h.free h.count (hc.plain hp (closed_sum g l β hk))
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_right hu (sq_nonneg _))
  obtain ⟨hl,hr⟩ := mass_near (show 1000 ≤ K by linarith) x y
  have hm : 0 ≤ mass K x y := (by positivity : 0 ≤ 997/1000 * theta K^2).trans hl
  refine divide_pair (theta_sq hK) ha h₂ hl hr ?_
  rw [show gain K x y * corr g l β u₀ v₀ x y * (1 / emptyW g l β n 0) =
    gain K x y * (corr g l β u₀ v₀ x y / emptyW g l β n 0) by ring]
  refine (hb.mass_error hp (charge_sum g l β hk u₀ v₀ x y)).trans (add_le_add ?_ h.marked)
  rw [← mul_assoc,mul_comm (101/1000:ℝ) α]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.source ha.le) hm

end Horizon
end Plaquette
