module

public import Plaquette.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! Counting the pairs of nearby blocks and averaging the absolute time separation. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Surface
set_option synthInstance.maxSize 4096


variable {N : ℕ}


def lag (i j : Fin N) := 80 * |(j.val:ℝ) - i.val|

theorem lag_zero (i : Fin N) : lag i i = 0 := by simp [lag]
theorem lag_swap (i j : Fin N) : lag i j = lag j i := by rw [lag,lag,abs_sub_comm]
theorem lag_pos (i j : Fin N) : 0 ≤ lag i j := by unfold lag; positivity

theorem lag_order {i j : Fin N} (h : i < j) : lag i j = stampTime i j := by
  have he : (i.val:ℝ) < j.val := by exact_mod_cast h
  rw [lag,abs_of_pos (sub_pos.mpr he),stampTime]

theorem lag_lt (i j : Fin N) : lag i j < 80*N := by
  unfold lag
  have hi : (i.val:ℝ) < N := by exact_mod_cast i.isLt
  have hj : (j.val:ℝ) < N := by exact_mod_cast j.isLt
  have he : |(j.val:ℝ)-i.val| < (N:ℝ) := abs_lt.mpr
    ⟨by linarith [Nat.cast_nonneg (α := ℝ) j.val],by linarith [Nat.cast_nonneg (α := ℝ) i.val]⟩
  linarith only [he]

def penalty (i j : Fin N) : ℝ :=
  4/10^9 + if lag i j < 4176 then 120000 else 0

theorem penalty_pos (i j : Fin N) : 0 ≤ penalty i j := by
  unfold penalty; split <;> norm_num

theorem penalty_swap (i j : Fin N) : penalty i j = penalty j i := by
  rw [penalty,penalty,lag_swap]

theorem near_count (i : Fin N) :
    #{j | lag i j < 4176} ≤ 106 := by
  have hh (j : Fin N) (hj : lag i j < 4176) : j.val < i.val+53 ∧ i.val < j.val+53 := by
    unfold lag at hj
    have he := abs_lt.mp (show |(j.val:ℝ)-i.val| < 53 by linarith only [hj])
    exact_mod_cast (show (j.val:ℝ) < i.val+53 ∧ (i.val:ℝ) < j.val+53 from
      ⟨by linarith,by linarith⟩)
  refine le_trans (card_le_card_of_injOn (t := range 106)
    (fun j : Fin N => j.val + 53 - i.val) ?_ ?_) (card_range _).le
  · intro j hj
    have ht := hh j (mem_filter.mp hj).2
    exact mem_range.mpr (by dsimp; omega)
  · intro j hj k hk he
    have ht := hh j (mem_filter.mp hj).2
    have hu := hh k (mem_filter.mp hk).2
    dsimp at he
    exact Fin.ext (by omega)

theorem penalty_row (hN : 10^20 ≤ N) (i : Fin N) :
    ∑ j, penalty i j ≤ N*(5/10^9) := by
  rw [show ∑ j, penalty i j =
      (∑ _ : Fin N, (4:ℝ)/10^9) + ∑ j : Fin N with lag i j < 4176, (120000:ℝ) by
        rw [sum_filter,← sum_add_distrib]; rfl]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hh : (#{j | lag i j < 4176}:ℝ) ≤ 106 := by exact_mod_cast near_count i
  have ht : (10:ℝ)^20 ≤ N := by exact_mod_cast hN
  linarith only [ht,hh]

theorem line_cost (n : ℕ) :
    ∑ i ∈ range n, |(n:ℝ)-i| = n*((n:ℝ)+1)/2 := by
  have he : ∑ i ∈ range n, (i:ℝ) = n*((n:ℝ)-1)/2 := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,ih,Nat.cast_succ]; ring
  have hh : ∀ i ∈ range n, |(n:ℝ)-i| = n-(i:ℝ) :=
    fun i hi => abs_of_pos (sub_pos.mpr (by exact_mod_cast mem_range.mp hi))
  rw [sum_congr rfl hh,Finset.sum_sub_distrib,he,sum_const,nsmul_eq_mul,card_range]
  ring

theorem plane_cost (n : ℕ) :
    ∑ i ∈ range n, ∑ j ∈ range n, |(j:ℝ)-i| = ((n:ℝ)^3-n)/3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    simp only [sum_range_succ (n := n),sum_add_distrib,ih,line_cost,sub_self,abs_zero,
      Nat.cast_succ]
    rw [sum_congr (s₁ := range n) rfl (fun i _ => abs_sub_comm (i:ℝ) (n:ℝ)),line_cost]
    ring

theorem lag_cost (N : ℕ) :
    ∑ i : Fin N, ∑ j, lag i j = 80 * ((N:ℝ)^3-N)/3 := by
  simp only [lag,← Finset.mul_sum]
  rw [mul_div_assoc,← plane_cost]
  rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ => ∑ j ∈ range N, |(j:ℝ)-i|)]
  exact congrArg (80 * ·) (sum_congr rfl fun i _ =>
    Fin.sum_univ_eq_sum_range (fun j : ℕ => |(j:ℝ)-i.val|) N)


end Surface
end Plaquette
