module

public import Plaquette.LightBinom
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! An explicit telescoping bound eliminates the need to sum a large table of random walk moments. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crystal
namespace Light
open Filter Topology Real

set_option maxHeartbeats 600000 in
theorem rest_step {j : ℕ} (hj : 2 ≤ j) :
    toll j * u (j+1)^2 + rest (j+1) ≤ rest j := by
  have hd : rest j - (toll j * u (j+1)^2 + rest (j+1)) =
      ((80*(j:ℝ)^2-26*j-85)/(256*(j+1)^3)) * u (2*j)*u j^2 := by
    unfold rest toll
    rw [Nat.mul_add,show 2*1 = 2 by rfl,show 2*j+2 = 2*j+1+1 by omega,
      u_next (2*j+1),u_next (2*j),u_next j]
    push_cast
    field_simp
    ring
  have hj' : 2 ≤ (j:ℝ) := by exact_mod_cast hj
  have hm : 0 ≤ 80*(j:ℝ)^2-26*j-85 := by nlinarith only [hj']
  rw [← sub_nonneg,hd]
  exact mul_nonneg (mul_nonneg (div_nonneg hm (by positivity)) (u_pos _).le) (sq_nonneg _)

theorem first_two :
    1/2 + toll 0 * u 1^2 + toll 1 * u 2^2 + rest 2 ≤ 1.209 := by
  norm_num [toll,rest,u,Nat.centralBinom,Nat.choose]

theorem walk_bound {N : ℕ} (hn : 2 ≤ N) :
    1/2 + (∑ j ∈ range N, toll j * u (j+1)^2) + rest N ≤ 1.209 := by
  induction N,hn using Nat.le_induction with
  | base =>
    rw [sum_range_succ,sum_range_succ,sum_range_zero,zero_add,← add_assoc]
    exact first_two
  | succ n hn ih =>
    rw [sum_range_succ]
    linarith only [ih,rest_step hn]

theorem walk_price (N : ℕ) :
    1/2 + (∑ j ∈ range N, toll j * u (j+1)^2) ≤ 1.209 := by
  have ht : ∑ j ∈ range N, toll j * u (j+1)^2 ≤
      ∑ j ∈ range (N+2), toll j * u (j+1)^2 :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      fun i _ _ => mul_nonneg (toll_pos _).le (sq_nonneg _)
  linarith only [ht,walk_bound (show 2 ≤ N+2 by omega),rest_pos (N+2)]


end Light
end Crystal
end Plaquette
