module

public import Plaquette.Annulus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Uniform summation of the critical power and of the normal exponential. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace PairScale
open Filter Topology Matrix
set_option synthInstance.maxSize 4096
variable {n k : ℕ} {a t : ℝ}

theorem length_one (n : ℕ) : 1 ≤ (side n:ℝ) := by
  exact_mod_cast (show 1 ≤ side n by unfold side;omega)

theorem length_pos (n : ℕ) : 0 < (side n:ℝ) := zero_lt_one.trans_le (length_one _)

theorem critical_sum (n : ℕ) (ht : t ≤ 1) :
    (∑ x : Site n, (1+(R x:ℝ))^(-t)) ≤ 8*(side n:ℝ)^(2-t) := by
  refine (shell_sum n (fun k => (1+(k:ℝ))^(-t)) (by intros;positivity)).trans ?_
  have hl := length_pos n
  calc
    _ ≤ ∑ _k ∈ range (side n), 8*(side n:ℝ)^(1-t) := by
      apply sum_le_sum
      intro k hk
      have h : (k:ℝ)+1 ≤ side n := by exact_mod_cast mem_range.mp hk
      rw [mul_assoc,add_comm (1:ℝ)]
      rw [show ((k:ℝ)+1)*((k:ℝ)+1)^(-t) = ((k:ℝ)+1)^(1-t) by
        rw [sub_eq_add_neg,Real.rpow_add (by positivity),Real.rpow_one]]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) h (sub_nonneg.mpr ht)) (by norm_num)
    _ = _ := by
      rw [sum_const,card_range,nsmul_eq_mul,show (2:ℝ)-t=1+(1-t) by ring,
        Real.rpow_add hl,Real.rpow_one]
      ring

theorem normal_partial (k : ℕ) :
    ∑ i ∈ range k, 8*((i:ℝ)+1)*(1/2:ℝ)^i = 32 - (16*(k:ℝ)+32)*(1/2:ℝ)^k := by
  induction k with
  | zero => norm_num
  | succ k ih => rw [sum_range_succ,ih,Nat.cast_succ,pow_succ];ring

theorem normal_sum (n : ℕ) : ∑ x : Site n, (1/2:ℝ)^R x ≤ 32 := by
  refine (shell_sum n (fun k => (1/2:ℝ)^k) (by intros;positivity)).trans ?_
  rw [normal_partial]
  exact sub_le_self _ (by positivity)

theorem average_minimum (n : ℕ) (ht : 0 ≤ t) (x : Site n) :
    (side n:ℝ)^(-t) ≤ (1+(R x:ℝ))^(-t) := by
  exact Real.rpow_le_rpow_of_nonpos (by positivity)
    (by rw [add_comm];exact_mod_cast inside x) (neg_nonpos.mpr ht)

end PairScale
end Plaquette
