module

public import Plaquette.Sizing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A summable product of the gradient and double-commutator budgets. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Crystal
namespace Sheet
open Flow
set_option synthInstance.maxSize 4096


variable {d k j : ℕ}


def fuel (k : ℕ) := 0.82 / (2*(k:ℝ)+1)

def allowance (k : ℕ) := fuel k - fuel (k+1)

theorem fuel_pos (k : ℕ) : 0 < fuel k := by unfold fuel; positivity

theorem allowance_pos (k : ℕ) : 0 ≤ allowance k := by
  unfold allowance fuel
  apply sub_nonneg.mpr
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by push_cast; linarith)

theorem spend (k : ℕ) : ∑ j ∈ range k, allowance j ≤ 0.82 := by
  rw [show (∑ j ∈ range k, allowance j) = fuel 0 - fuel k from sum_range_sub' fuel k]
  exact (sub_le_self _ (fuel_pos k).le).trans (by norm_num [fuel])

theorem safe (hk : k ≤ d) : expenditure d k * breadth d k ≤ allowance k ^ 2 := by
  have h : 0 ≤ (k:ℝ) := by positivity
  unfold expenditure linePrice breadth allowance fuel
  rw [size_of_le hk]
  rcases hk.eq_or_lt with e|e
  · subst d
    rw [size_last,pref,ite_eq_left rfl]
    push_cast
    field_simp
    linarith only [h,sq_nonneg (k:ℝ),pow_nonneg h 3,pow_nonneg h 4,pow_nonneg h 5,
      pow_nonneg h 6,pow_nonneg h 7,pow_nonneg h 8]
  · rw [size_of_le e,pref,ite_eq_right e.ne]
    push_cast
    field_simp
    linarith only [h,sq_nonneg (k:ℝ),pow_nonneg h 3,pow_nonneg h 4,pow_nonneg h 5,
      pow_nonneg h 6,pow_nonneg h 7,pow_nonneg h 8]

def fraction (d k : ℕ) := size d k / size d (k+1)

theorem fraction_pos (d k : ℕ) : 0 < fraction d k := div_pos (size_pos _ _) (size_pos _ _)

theorem fraction_le (d k : ℕ) : fraction d k ≤ 1 := by
  rw [fraction,div_le_iff₀ (size_pos _ _),one_mul,size,size]
  exact_mod_cast (show count d k ≤ count d (k+1) by unfold count; omega)

theorem contact (hk : k ≤ d) : (2*(1-fraction d k ^ 2))^2 ≤ 10000*expenditure d k := by
  have h : 0 ≤ (k:ℝ) := by positivity
  unfold expenditure linePrice fraction
  rw [size_of_le hk]
  rcases hk.eq_or_lt with e|e
  · subst d
    rw [size_last,pref,ite_eq_left rfl]
    field_simp
    linarith only [h,sq_nonneg (k:ℝ),pow_nonneg h 3,pow_nonneg h 4,pow_nonneg h 5,
      pow_nonneg h 6,pow_nonneg h 7,pow_nonneg h 8]
  · rw [size_of_le e,pref,ite_eq_right e.ne]
    push_cast
    field_simp
    linarith only [h,sq_nonneg (k:ℝ),pow_nonneg h 3,pow_nonneg h 4,pow_nonneg h 5,
      pow_nonneg h 6,pow_nonneg h 7,pow_nonneg h 8]

end Sheet

end Crystal
end Plaquette
