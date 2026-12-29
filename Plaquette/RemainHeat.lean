module

public import Plaquette.HeatValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! The remaining covariance is positive on neutral charges. Monotonicity on all charges holds for every intermediate increment. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Height
open Tensor

variable {n : ℕ}


def stock (n j : ℕ) := inverseL n - reg n j
def part (n j k : ℕ) := reg n k - reg n j

theorem bil_diff (A B : Op n) (x y : Face n) : bil (A-B) x y = bil A x y - bil B x y := by
  rw [bil,sub_mulVec,dotProduct_sub]; rfl

theorem stock_nonneg (j : ℕ) {f : Face n} (hf : ∑ x, f x = 0) :
    0 ≤ bil (stock n j) f f := by
  rw [bil,stock,reg,inverseL,← kernel_sub,kernel_quad]
  refine sum_nonneg fun i _ => ?_
  by_cases h : freq i = 0
  · rw [coef_zero hf h]; simp
  have hx := (level_band i).1.lt_of_ne (Ne.symm h)
  have hp := (reg_strict (level_band i) j).1
  rw [← reg_remain] at hp
  have he : 0 < (freq i)⁻¹-regCut (freq i) j := by
    rw [sub_pos,← one_div,lt_div_iff₀ hx,mul_comm]
    exact sub_pos.mp hp
  exact mul_nonneg he.le (sq_nonneg _)

theorem reg_symm (n j : ℕ) : (reg n j).IsSymm := kernel_symm _ _
theorem part_symm (n j k : ℕ) : (part n j k).IsSymm :=
  (reg_symm n k).sub (reg_symm n j)
theorem stock_symm (n j : ℕ) : (stock n j).IsSymm :=
  (kernel_symm n (fun x => x⁻¹)).sub (reg_symm n j)

variable {j k : ℕ}

theorem part_local (n : ℕ) (h : j ≤ k) : Localized (12*spanR k) (part n j k) :=
  (reg_local n k).sub ((reg_local n j).mono (Nat.mul_le_mul_left _ (span_mono h)))

theorem reg_mono (h : j ≤ k) (f : Face n) : bil (reg n j) f f ≤ bil (reg n k) f f := by
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ i _ ih =>
    rw [step_reg,bil_split]
    refine ih.trans (le_add_of_nonneg_right ?_)
    by_cases h : f = 0
    · simp [h,bil]
    exact (inc_pos i h).le

theorem part_nonneg (h : j ≤ k) (f : Face n) : 0 ≤ bil (part n j k) f f := by
  rw [part,bil_diff]
  exact sub_nonneg.mpr (reg_mono h f)

theorem part_charge (h : j < k) (a : ℕ) {o : Site n} {f : Face n}
    (hs : Within o (a*spanR j) f) :
    (∑ x, f x)^2 ≤ 32*(2*(a:ℝ)+25)^2 * bil (part n j k) f f := by
  have hm := reg_mono (Nat.succ_le_of_lt h) f
  rw [step_reg,bil_split] at hm
  rw [part,bil_diff]
  exact (inc_charge j a hs).trans (mul_le_mul_of_nonneg_left
    (show bil (inc n j) f f ≤ _ by linarith only [hm]) (by positivity))

theorem step_heat (j k : ℕ) (x y : Face n) :
    heat (stock n j) x y = heat (part n j k) x y * heat (stock n k) x y := by
  rw [← heat_join,stock,part,stock,show reg n k - reg n j + (inverseL n - reg n k) =
    inverseL n - reg n j by abel]

end Height
end Plaquette
