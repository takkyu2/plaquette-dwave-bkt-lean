module

public import Plaquette.Widths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Uniform polynomial bounds for the finite corrections and a nonvanishing margin on both sides of the interpolation. -/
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


namespace Width
variable (ha : Big a)
include ha

theorem fixed : Cap a (mass (low a)) 7 := by
  rw [show mass (low a) = (400*(40/9)^3)*a^6 by rw [mass,low,div_pow,div_div_eq_mul_div];ring]
  exact (ha.const (by norm_num) (by norm_num)).mul (ha.self.pow 6)

theorem small (hx : x ∈ interval a) :
    Cap a (exp (|-x| * mass (low a)) - 1) (-1990) := by
  have hb : Cap a (|-x| * mass (low a)) (-1991) :=
    ((ha.power (-1998)).lower (abs_nonneg _) (by rw [abs_neg]; exact abs_le.mpr hx)).mul (fixed ha)
  let y := |-x| * mass (low a)
  have hh : exp y - 1 ≤ exp 1 * y := by
    have ht := tangent y 0
    rw [exp_zero] at ht
    linarith only [ht,mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (hb.le_one (by decide))) hb.pos]
  exact (ha.real_exp.mul hb).lower (sub_nonneg.mpr (one_le_exp_iff.mpr hb.pos)) hh

theorem margin (hx : x ∈ interval a) :
    (exp (|-x| * mass (low a)) - 1)*mass (low a) ≤ 1/40000 := by
  have hc := (((small ha hx).mul (fixed ha)).mul
    (ha.const (f:=40000) (by norm_num) (by norm_num))).le_one (by decide)
  exact (le_div_iff₀ (by norm_num)).mpr hc

theorem envelope (hx : x ∈ interval a) (n : ℕ) :
    price (rate (low a)) (size n) (coeff a n x) ≤ a^(-1990:ℤ) := by
  have hh := ratio_cost (low_pos ha) (low_small ha) (start ha) (limits ha hx).1 n
  exact (show price (rate (low a)) (size n) (ratioCut n (target a) (-x)) ≤
      exp (|-x| * mass (low a)) - 1 by linarith only [hh]).trans (small ha hx).bound

theorem gap : phase a ≤ change a / 20000 := by
  rw [le_div_iff₀ (by norm_num)]
  exact ((ha.power (-2004)).mul (ha.const (f:=20000) (by norm_num) (by norm_num))).le (by decide)

theorem gain (hx : x ∈ interval a) (he : z*(-x) = change a) (hz : |-x| = change a)
    (hy : y ∈ Set.Icc (1/2:ℝ) 1) (n : ℕ) :
    phase a ≤ z * Seed.slopeSum (root a x) y (band (size n)) (coeff a n x) := by
  have hh := ratio_margin ha (low_pos ha) (low_small ha) (start ha)
    (limits ha hx).1 (stop ha) ((limits ha hx).2.trans (upper ha)) (root_mem ha hx) hy
    (margin ha hx) (he.trans hz.symm) n
  rw [hz] at hh
  exact (gap ha).trans hh

end Width

end Theta
end Plaquette
