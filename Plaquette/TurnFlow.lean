module

public import Plaquette.PlateGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-! Average the two orders of expanding a square and realize the difference of weights. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Crystal
namespace Sheet
open Flow
set_option synthInstance.maxSize 4096


variable {d k j : ℕ}


def meanLine (x : Cycle d) (k : ℕ) (u : Cycle d) :=
  (rho x k u + rho x (k+1) u)/2

def fans (x : Board d) (k : ℕ) : Pipes d :=
  ![field (send (x 0) k) (meanLine (x 1) k), field (meanLine (x 0) k) (send (x 1) k)]

theorem first_lane (x : Cycle d) (hk : k ≤ d) (A : Cycle d → ℝ) (f : Signal d) :
    inner (field (send x k) A) (grad f 0) =
      inner (field (rho x k) A - field (rho x (k+1)) A) f := by
  simp only [inner,board_sum,grad,shift₀,Pi.sub_apply]
  rw [sum_comm,sum_comm (f := fun i j =>
    (field (rho x k) A ![i,j] - field (rho x (k+1)) A ![i,j]) * f ![i,j])]
  refine sum_congr rfl fun j _ => ?_
  change (∑ i, send x k i * A j * (f ![i,j] - f ![i+1,j])) =
    ∑ i, (rho x k i * A j - rho x (k+1) i * A j) * f ![i,j]
  have he := congrArg (A j * ·) (send_cost x hk (fun i => f ![i,j]))
  simp only [mul_sub,Finset.mul_sum,sub_mul,mul_left_comm,mul_comm,
    sum_sub_distrib] at he ⊢
  exact he

theorem other_lane (x : Cycle d) (hk : k ≤ d) (A : Cycle d → ℝ) (f : Signal d) :
    inner (field A (send x k)) (grad f 1) =
      inner (field A (rho x k) - field A (rho x (k+1))) f := by
  simp only [inner,board_sum,grad,shift₁,Pi.sub_apply]
  refine sum_congr rfl fun i _ => ?_
  change (∑ j, A i * send x k j * (f ![i,j] - f ![i,j+1])) =
    ∑ j, (A i * rho x k j - A i * rho x (k+1) j) * f ![i,j]
  have he := congrArg (A i * ·) (send_cost x hk (fun j => f ![i,j]))
  simp only [mul_sub,Finset.mul_sum,sub_mul,mul_assoc,sum_sub_distrib] at he ⊢
  exact he

theorem staged (x : Board d) (hk : k ≤ d) :
    Current (pad x k - pad x (k+1)) (fans x k) := by
  intro f
  rw [action,Fin.sum_univ_two]
  change inner (field (send (x 0) k) (meanLine (x 1) k)) (grad f 0) +
    inner (field (meanLine (x 0) k) (send (x 1) k)) (grad f 1) = _
  rw [first_lane _ hk,other_lane _ hk,inner,inner,inner,← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  simp only [Pi.sub_apply,pad,field,meanLine]
  ring

end Sheet

end Crystal
end Plaquette
