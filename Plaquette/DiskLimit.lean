module

public import Plaquette.DiskGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Finite support approximants converge uniformly over both the current and the reference interpolation interval. -/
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


def fault (q d : ℝ) (n : ℕ) := exp (d*mass q) *
    ((d^2*(2/q^2))/((n+1:ℕ):ℝ) + d * (shrink q (2*(n+1)) * mass q))

theorem fault_pos (hq : 0 < q) (hd : 0 ≤ d) (n : ℕ) : 0 ≤ fault q d n := by
  have := mass_pos hq
  have := shrink_pos q (2*(n+1))
  unfold fault; positivity

theorem fault_mono (hq : 0 < q) (hv : 0 ≤ v) (hd : v ≤ d) (n : ℕ) :
    fault q v n ≤ fault q d n := by
  have hh := mass_pos hq
  have ht := shrink_pos q (2*(n+1))
  unfold fault
  refine mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hd hh.le))
    (add_le_add ?_ (mul_le_mul_of_nonneg_right hd (by positivity)))
    (by positivity) (exp_pos _).le
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv hd 2)
    (by positivity)) (by positivity)

theorem ratio_error (hq : 0 < q) (hu : q ≤ 1) (ht : q ≤ t)
    (hv : q ≤ t+v) (hd : |v| ≤ d) (n : ℕ) (k : ℤ) :
    |bell t k - con (size n) (lift (ratioCut n t v)) (bell (t+v)) k| ≤ fault q d n := by
  have he := walk_error hq hu (grid_low ht hv n) (2*(n+1)) k
  rw [ceiling,spacing_abs,grid_end] at he
  refine he.trans (le_trans (le_of_eq ?_) (fault_mono hq (abs_nonneg v) hd n))
  rw [trunc, mul_comm ((n+1:ℕ):ℝ),mul_assoc,mul_add,← mul_assoc _ (|spacing v n|),spacing_abs,
    fault,sq_abs]
  simp only [spacing,Nat.cast_succ]
  field_simp

theorem fault_limit (hq : 0 < q) (d : ℝ) :
    Tendsto (fault q d) atTop (𝓝 0) := by
  have hl : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have ht : Tendsto (fun n : ℕ => shrink q (2*(n+1))) atTop (𝓝 0) := by
    have hh := Real.tendsto_exp_atBot.comp
      (hl.atTop_mul_const_of_neg (by linarith : -2*q/9 < 0))
    refine hh.congr fun n => ?_
    simp only [Function.comp_apply,shrink,Nat.cast_mul,Nat.cast_ofNat]
    congr 1;ring
  unfold fault
  simpa only [zero_mul,mul_zero,zero_add] using ((hl.const_div_atTop (d^2*(2/q^2))).add
    ((ht.mul_const (mass q)).const_mul d)).const_mul (exp (d*mass q))

end Theta
end Plaquette
