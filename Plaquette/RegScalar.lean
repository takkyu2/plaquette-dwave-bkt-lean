module

public import Plaquette.KernelStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Keep a positive diagonal reserve in the unintegrated covariance. Integrate I/16 first to handle the Poisson series. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Height
open Tensor


def reserve (j : ℕ) := 1 / (spanR j:ℝ)^12

def hold (j : ℕ) := if j = 0 then -(1/16:ℝ) else reserve j

def regPass (x : ℝ) (j : ℕ) := pass x j + hold j * x
def regCut (x : ℝ) (j : ℕ) := (∑ i ∈ range j, shell x i) - hold j
def regSlice (x : ℝ) (j : ℕ) := shell x j + (hold j - hold (j+1))

theorem reg_step (x : ℝ) (j : ℕ) :
    regCut x (j+1) = regCut x j + regSlice x j := by
  unfold regCut regSlice
  rw [sum_range_succ]
  ring

theorem reg_remain (x : ℝ) (j : ℕ) : 1 - x*regCut x j = regPass x j := by
  induction j with
  | zero => simp [regCut,regPass,start_pass]; ring
  | succ j ih =>
    rw [reg_step,mul_add,← sub_sub,ih,regPass,regPass,regSlice]
    linarith only [splitting x j]

theorem reserve_pos (j : ℕ) : 0 < reserve j := by unfold reserve spanR; positivity
theorem next_reserve (j : ℕ) : hold (j+1) = reserve j/4096 := by
  rw [hold,ite_eq_right (Nat.succ_ne_zero j),reserve,reserve,span_next]
  push_cast
  rw [mul_pow]
  ring

theorem hold_price (j : ℕ) : (spanR j:ℝ)^12 * |hold j - hold (j+1)| ≤ 1 := by
  by_cases h : j = 0
  · subst j; norm_num [next_reserve,hold,reserve,spanR]
  have hh := reserve_pos j
  have he : (spanR j:ℝ)^12 * reserve j = 1 := by unfold reserve spanR; field_simp
  rw [next_reserve,hold,ite_eq_right h,abs_of_nonneg (by linarith)]
  linarith

theorem hold_abs (j : ℕ) : (spanR j:ℝ)^12 * |hold j| ≤ 1 := by
  by_cases h : j = 0
  · subst j; norm_num [hold,spanR]
  rw [hold,ite_eq_right h,abs_of_pos (reserve_pos _)]
  unfold reserve spanR
  field_simp
  exact le_rfl

variable {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 8)
include hx
theorem reg_positive (j : ℕ) : shell x j/4 < regSlice x j := by
  rw [regSlice,next_reserve]
  by_cases h : j = 0
  · subst j
    have he := (shell_band hx 0).1
    norm_num [spanR,reserve,hold,start_pass] at he ⊢
    linarith
  rw [hold,ite_eq_right h]
  linarith [shell_pos hx j,reserve_pos j]

theorem reg_nonneg (j : ℕ) : 0 < regSlice x j :=
  lt_of_le_of_lt (by have := shell_pos hx j; positivity) (reg_positive hx j)

theorem reg_start (j : ℕ) : 1/16 ≤ regCut x j := by
  induction j with
  | zero => simp [regCut,hold]
  | succ j ih =>
    rw [reg_step]
    exact le_trans ih (le_add_of_nonneg_right (reg_nonneg hx j).le)

theorem reg_strict (j : ℕ) : regPass x j ∈ Set.Ioc (0:ℝ) 1 := by
  refine ⟨?_,?_⟩
  · rcases hx.1.eq_or_lt with h|h
    · rw [← h,regPass,unit_pass,mul_zero,add_zero]; norm_num
    cases j with
    | zero =>
      rw [regPass,start_pass,hold,ite_eq_left rfl]
      linarith [hx.2]
    | succ j =>
      rw [regPass,next_reserve]
      exact add_pos_of_nonneg_of_pos (pass_unit hx _).1
        (mul_pos (div_pos (reserve_pos _) (by norm_num)) h)
  rw [← reg_remain]
  exact sub_le_self _ (mul_nonneg hx.1 (le_trans (by norm_num) (reg_start hx j)))

end Height
end Plaquette
