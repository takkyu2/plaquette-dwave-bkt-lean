module

public import Plaquette.Ribbons
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! Logarithmic spreading cost up to an arbitrary planar radius. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Crystal
namespace Sheet
open Flow
set_option synthInstance.maxSize 4096


variable {d k j : ℕ}


def cascade (x : Board d) (k : ℕ) := ∑ j ∈ range k, fans x j

theorem cascade_div (x : Board d) (hk : k ≤ d+1) :
    Current (atomAt x - pad x k) (cascade x k) := by
  intro f
  have hh (j : ℕ) (hj : j ∈ range k) :
      action (fans x j) (grad f) = inner (pad x j) f - inner (pad x (j+1)) f := by
    rw [staged x (show j ≤ d by have := mem_range.mp hj; omega) f]
    simp only [inner,Pi.sub_apply,sub_mul,sum_sub_distrib]
  rw [cascade,action_sum,sum_congr rfl hh,sum_range_sub',pad_zero]
  simp only [inner,Pi.sub_apply,sub_mul,sum_sub_distrib]

theorem log_step (k : ℕ) :
    1/(2*((k:ℝ)+1)) ≤ Real.log (k+1+1:ℝ) - Real.log (k+1:ℝ) := by
  have hh := Real.log_le_sub_one_of_pos
    (by positivity : 0 < ((k:ℝ)+1)/(k+1+1))
  rw [Real.log_div (by positivity) (by positivity)] at hh
  have he : 1/(2*((k:ℝ)+1)) ≤ 1-((k:ℝ)+1)/(k+1+1) := by
    field_simp
    linarith only [Nat.cast_nonneg (α := ℝ) k]
  linarith only [hh,he]

theorem unit_budget (hk : k ≤ d) :
    (2 * (∑ j ∈ range k, share j k) + share k k) * (2*(size d k)⁻¹) ≤
      1/(2*((k:ℝ)+1)) := by
  rw [share_total,size_of_le hk]
  field_simp
  have h := Nat.cast_nonneg (α := ℝ) k
  linarith only [h,sq_nonneg (k:ℝ),pow_nonneg h 3]

theorem cascade_log (x : Board d) (hk : k ≤ d+1) :
    action (cascade x k) (cascade x k) ≤ Real.log ((k:ℝ)+1) := by
  induction k with
  | zero => simp [cascade,action,inner]
  | succ k ih =>
    have hu : k ≤ d := by omega
    have he := sum_le_sum (s := range k) fun j hj => shared_fans x (mem_range.mp hj).le hu
    rw [← Finset.sum_mul,← action_sum] at he
    have hi := ih (by omega)
    unfold cascade at hi
    rw [cascade,sum_range_succ,action_next,Nat.cast_succ]
    linarith only [he,hi,shared_fans x le_rfl hu,unit_budget hu,log_step k]

end Sheet

end Crystal
end Plaquette
