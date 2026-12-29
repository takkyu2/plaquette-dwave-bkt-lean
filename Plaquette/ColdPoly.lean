module

public import Plaquette.BellCold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Finite Neumann sums at a single narrow Gaussian with a direct residual bound. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Theta
open Filter Topology Real
open Coarse.Choices
open scoped Classical

variable {u v w a b c t x y q s h d r p M N : ℝ} {j k l m : ℤ} {i n L : ℕ}

variable {f g F G : ℤ → ℝ} {S : Set ℝ} {A B : ℝ → ℤ → ℝ} {z : ℝ}


def undo (n : ℕ) : ℕ → ℤ → ℝ
  | 0 => point
  | i+1 => lift (con n (cold n) (undo n i))

theorem undo_small (n i : ℕ) : Small (n*i) (undo n i) := by
  induction i with
  | zero => exact point_small _
  | succ i ih =>
    rw [undo,Nat.mul_succ,add_comm]
    exact ((cold_small n).con ih).lift

theorem undo_price (hd : d ∈ Set.Icc (0:ℝ) 1) (n i : ℕ) :
    price d (n*i) (undo n i) ≤ 2 := by
  induction i with
  | zero => rw [undo,price_point];norm_num
  | succ i ih =>
    rw [undo,Nat.mul_succ,add_comm]
    refine (price_lift ..).trans (le_trans (add_le_add le_rfl
      ((price_con hd.1 n (undo_small n i) (cold n)).trans
        (mul_le_mul (cold_price hd.2 n) ih (price_nonneg ..) (by norm_num)))) ?_)
    norm_num

theorem con_unit (hf : Small n f) : con n f point = f := by
  funext k
  by_cases h : k ∈ band n
  · simp [con,point,sub_eq_zero,h]
  simp [con,point,sub_eq_zero,h,hf.vanish k h]

theorem undo_apply (n i : ℕ) (F : ℤ → ℝ) (k : ℤ) :
    con (n*(i+1)) (undo n (i+1)) F k =
      F k + con n (cold n) (con (n*i) (undo n i) F) k := by
  rw [undo,Nat.mul_succ,add_comm,con_lift,touch,con_assoc _ (undo_small ..)]

theorem undo_error (n i : ℕ) (k : ℤ) :
    |point k - con (n*i) (undo n i) (bell 6) k| ≤ 2*exp (-(n:ℝ)) + (1/2)^i := by
  induction i generalizing k with
  | zero =>
    rw [undo,con_point,pow_zero]
    have h₀ : 0 ≤ point k ∧ point k ≤ 1 := by unfold point;split <;> norm_num
    rw [abs_le]
    constructor <;> linarith [exp_pos (-(n:ℝ)),bell_le_one (by norm_num : (0:ℝ)≤6) k,
      bell_nonneg 6 k]
  | succ i ih =>
    have hh := con_difference (by norm_num : (0:ℝ) ≤ 1) n (cold n) ih k
    rw [con_unit (cold_small n)] at hh
    have he := hh.trans (mul_le_mul_of_nonneg_right (cold_price (d:=1) le_rfl n) (by positivity))
    rw [undo_apply,pow_succ,abs_le]
    obtain ⟨h₁,h₂⟩ := abs_le.mp he
    obtain ⟨h₃,h₄⟩ := abs_le.mp (cold_error n k)
    constructor <;> linarith only [h₁,h₂,h₃,h₄]

end Theta
end Plaquette
