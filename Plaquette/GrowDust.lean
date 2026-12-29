module

public import Plaquette.GrowCheck
public import Plaquette.GrowLeak
public import Plaquette.IntegerGauss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A single summable additive error for all pair locations. It covers the winding tails even after division by the spin wave factor. -/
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

open scoped Classical
def shell (w : Winding) := Real.exp (-1*size w)
def toll (p A : ℝ) (n : ℕ) (w : Winding) :=
  ((side n:ℝ)^2 * leak p n + if near n w then 0 else |A|) * shell w

theorem shell_pos (w : Winding) : 0 < shell w := Real.exp_pos _

theorem toll_nn (p A : ℝ) (n : ℕ) (w : Winding) : 0 ≤ toll p A n w := by
  have := leak_pos p n
  have := shell_pos w
  unfold toll
  split <;> positivity

theorem nearby (h : near n w) (p A : ℝ) : (side n:ℝ) * leak p n ≤ toll p A n w := by
  rw [toll,ite_eq_left h,add_zero,shell,neg_one_mul,Real.exp_neg,← div_eq_mul_inv,
    le_div_iff₀ (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_left h.le (mul_nonneg (by positivity) (leak_pos p _))).trans_eq ?_
  ring

theorem remote (h : ¬ near n w) (p A : ℝ) : A * shell w ≤ toll p A n w := by
  rw [toll,ite_eq_right h]
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans
    (le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (leak_pos p _)))) (shell_pos _).le

theorem outside (h : ¬ near n w) {v : ℝ} (ht : |v| ≤ M * Real.exp (-2*size w))
    (hb : 0 ≤ b) (hh : b ≤ side n) : |b*v| ≤ M * shell w := by
  have hv : (side n:ℝ) ≤ Real.exp (size w) := le_of_not_gt h
  rw [abs_mul,abs_of_nonneg hb]
  refine (mul_le_mul (hh.trans hv) ht (abs_nonneg _) (Real.exp_pos _).le).trans_eq ?_
  rw [mul_left_comm,← Real.exp_add,shell,show size w + -2*size w = -1*size w by ring]

theorem charge (w : Winding) (i : Bool) : square i w * shell w ≤
    2 * Real.exp (-(1/2)*size w) := by
  have he := Real.pow_div_factorial_le_exp (|(w i:ℝ)|/2) (by positivity) 2
  norm_num [div_pow,sq_abs,Nat.factorial] at he
  have ht : |(w i:ℝ)| ≤ size w := by
    unfold size
    cases i <;> linarith [abs_nonneg (w true:ℝ),abs_nonneg (w false:ℝ)]
  have hs : square i w ≤ 2 * Real.exp (size w/2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (show |(w i:ℝ)|/2 ≤ size w/2 by linarith)) (by norm_num : (0:ℝ) ≤ 2))
    rw [square]
    linarith
  refine (mul_le_mul_of_nonneg_right hs (shell_pos w).le).trans_eq ?_
  rw [shell,mul_assoc,← Real.exp_add,show size w/2 + -1*size w = -(1/2)*size w by ring]

end Horizon
end Plaquette
