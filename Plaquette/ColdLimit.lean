module

public import Plaquette.ColdPoly
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A bounded family of finite real even approximate inverses for any fixed positive Gaussian width. -/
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


def breadth (n : ℕ) := n*n + size n
def inverse (t : ℝ) (n : ℕ) := con (n*n) (undo n n) (lift (ratioCut n 6 (t-6)))
def inverseCost (q : ℝ) := 2 * exp (6*mass q)
def inverseError (q : ℝ) (n : ℕ) :=
  (2*exp (-(n:ℝ)) + (1/2)^n) + 2*fault q 6 n

theorem rate_band (hq : 0 < q) (hu : q ≤ 1) : rate q ∈ Set.Icc (0:ℝ) 1 :=
  ⟨(rate_pos hq).le,by unfold rate;linarith⟩

theorem inverse_small (t : ℝ) (n : ℕ) : Small (breadth n) (inverse t n) :=
  (undo_small ..).con (ratio_small ..).lift

theorem inverse_cost (hq : 0 < q) (hu : q ≤ 1) (ht : t ∈ Set.Icc q 6) (n : ℕ) :
    price (rate q) (breadth n) (inverse t n) ≤ inverseCost q := by
  have hd := rate_band hq hu
  have hr := (price_lift ..).trans (ratio_cost hq hu (by linarith : q ≤ 6)
    (show q ≤ 6+(t-6) by linarith [ht.1]) n)
  have hv : |t-6| ≤ 6 := abs_le.mpr (by constructor <;> linarith [ht.1,ht.2])
  have hx := (mul_le_mul (undo_price hd n n) (hr.trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hv (mass_pos hq).le))) (price_nonneg ..) (by norm_num))
  exact (price_con hd.1 _ (ratio_small ..).lift _).trans hx

theorem inverse_error (hq : 0 < q) (hu : q ≤ 1) (ht : t ∈ Set.Icc q 6)
    (n : ℕ) (k : ℤ) :
    |point k - con (breadth n) (inverse t n) (bell t) k| ≤ inverseError q n := by
  have hv : |t-6| ≤ 6 := abs_le.mpr (by constructor <;> linarith [ht.1,ht.2])
  have hr := ratio_error hq hu (by linarith : q ≤ 6)
    (show q ≤ 6+(t-6) by linarith [ht.1]) hv n
  rw [add_sub_cancel] at hr
  have hd := rate_band hq hu
  have h₁ := (con_difference hd.1 (n*n) (undo n n) hr k).trans
    (mul_le_mul_of_nonneg_right (undo_price hd n n) (fault_pos hq (by norm_num) n))
  rw [breadth,inverse,con_assoc _ (ratio_small ..).lift]
  exact (abs_sub_le ..).trans (add_le_add (undo_error n n k) h₁)

theorem inverse_limit (hq : 0 < q) : Tendsto (inverseError q) atTop (𝓝 0) := by
  have h₀ : Tendsto (fun n : ℕ => exp (-(n:ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  have h₁ := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  unfold inverseError
  simpa only [mul_zero,zero_add] using ((h₀.const_mul 2).add h₁).add
    ((fault_limit hq 6).const_mul 2)

end Theta
end Plaquette
