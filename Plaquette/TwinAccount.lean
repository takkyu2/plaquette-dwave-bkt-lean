module

public import Plaquette.TwinRatio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Exact sector formulas using the nonvanishing reference sector. Applies in the canonical and grand canonical ensembles. -/
@[expose] public section
noncomputable section
open Finset Filter Topology
namespace Plaquette
namespace Harmonic



open Matrix NormedSpace Flux
set_option synthInstance.maxSize 4096
variable {n : ℕ} {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]
  (c : Cell P I E) (k : Option ℕ) (β : ℝ)

theorem closed_sum (hk : valid (Mode n P) k) :
    HasSum (closedRatio c k β n) (1 / emptyW c k β n 0) :=
  (empty_total c k β hk).div_const _

theorem charge_sum (hk : valid (Mode n P) k)
    (u w : Fin 4 → P) (x y : Site n) :
    HasSum (pairRatio c k β u w x y) (corr c k β u w x y / emptyW c k β n 0) :=
  (pair_total c k β hk u w x y).div_const _

theorem response_sum (hk : valid (Mode n P) k) (hβ : 0 < β) (a : Bool) :
    HasSum (fun m => square a m * closedRatio c k β n m)
      (β*stiffness c n k β a / emptyW c k β n 0) := by
  exact ((joint_response c k β hk hβ a).div_const _).congr_fun
    (fun m => (mul_div_assoc _ _ _).symm)

theorem pair_quotient (hk : valid (Mode n P) k) (hβ : 0 ≤ β)
    (u w : Fin 4 → P) (x y : Site n) :
    corr c k β u w x y =
      (∑' m, pairRatio c k β u w x y m) / (∑' m, closedRatio c k β n m) := by
  rw [(charge_sum c k β hk u w x y).tsum_eq,(closed_sum c k β hk).tsum_eq,
    div_div_div_cancel_right₀ (center_pos c k β hk hβ).ne',div_one]

theorem response_quotient (hk : valid (Mode n P) k) (hβ : 0 < β) (a : Bool) :
    β*stiffness c n k β a =
      (∑' m, square a m * closedRatio c k β n m) / (∑' m, closedRatio c k β n m) := by
  rw [(response_sum c k β hk hβ a).tsum_eq,(closed_sum c k β hk).tsum_eq,
    div_div_div_cancel_right₀ (center_pos c k β hk hβ.le).ne',div_one]

end Harmonic
end Plaquette
