module

public import Plaquette.ToneShape
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

/-! Two complementary estimates of the cost of a transverse displacement. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Height
namespace Diagonal
open Matrix Real Filter Topology
open scoped ComplexConjugate
set_option synthInstance.maxSize 4096
variable {n : ℕ}


theorem mass_sq (q : Coord n) : mass q = ‖1-e q‖^2 := by
  have h := circle q
  rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im,mass]
  unfold C S at *
  linarith only [h]

theorem mass_lift (q b : Coord n) :
    mass (q*b) ≤ (rad b:ℝ)^2 * mass q := by
  have hh : mass (q*b) = mass (q*(rad b:Coord n)) := by
    rcases short_repr b with he|he
    · exact congrArg (fun x => mass (q*x)) he
    refine (congrArg (fun x => mass (q*x)) he).trans ?_
    rw [mul_neg,mass,mass,C_neg]
  rw [hh,mass_sq,mass_sq,← mul_pow,← e_pow,← geom_sum_mul_neg,norm_mul]
  apply pow_le_pow_left₀ (by positivity)
  refine mul_le_mul_of_nonneg_right (le_trans (norm_sum_le _ _) ?_) (norm_nonneg _)
  simp [norm_pow]

theorem mass_low (q : Coord n) : 16 * (rad q:ℝ)^2 ≤ (side n:ℝ)^2 * mass q := by
  by_cases hq : q = 0
  · subst q
    simp [mass,rad]
  have h := pow_le_pow_left₀ (by positivity) (sin_rad hq) 2
  rw [mass,C_eq,cos_two_mul']
  linarith only [h,congrArg (fun t => (side n:ℝ)^2*t) (sin_sq_add_cos_sq (ang q))]

def shiftCost (a b q : Coord n) := line q a * (1-C (q*b))

theorem shift_pos (a b q : Coord n) : 0 ≤ shiftCost a b q := by
  by_cases hq : q = 0
  · subst q; simp [shiftCost]
  exact mul_nonneg (line_pos hq _) (sub_nonneg.mpr ((le_abs_self _).trans (abs_C _)))

theorem line_mul {q : Coord n} (hq : q ≠ 0) (a : Coord n) :
    rad a * line q a * mass q ≤ 1 :=
  (mul_le_mul_of_nonneg_right (line_bound hq a) (mass_pos hq).le).trans_eq
    (inv_mul_cancel₀ (mass_pos hq).ne')

theorem shift_low (a b q : Coord n) (hb : rad b ≤ rad a) (ha : rad a ≠ 0) :
    2 * shiftCost a b q ≤ rad a := by
  by_cases hq : q = 0
  · subst q; simp [shiftCost]
  have hh : (rad b:ℝ)^2 ≤ (rad a:ℝ)^2 :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast hb) _
  have he := (mass_lift q b).trans (mul_le_mul_of_nonneg_right hh (mass_pos hq).le)
  rw [mass] at he
  apply le_of_mul_le_mul_right _ (show 0 < (rad a:ℝ) by positivity)
  unfold shiftCost
  linarith only [mul_le_mul_of_nonneg_left he
      (mul_nonneg (show 0 ≤ (rad a:ℝ) by positivity) (line_pos hq a)),
    mul_le_mul_of_nonneg_left (line_mul hq a) (show 0 ≤ (rad a:ℝ)^2 by positivity)]

theorem shift_high (a b q : Coord n) :
    8 * rad a * (rad q:ℝ)^2 * shiftCost a b q ≤ (side n:ℝ)^2 := by
  by_cases hq : q = 0
  · subst q; simp [shiftCost]; positivity
  have he : shiftCost a b q ≤ 2 * line q a := by
    unfold shiftCost
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp (abs_C (q*b))).1 (line_pos hq a)]
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ 8 * (rad a:ℝ) * (rad q:ℝ)^2 by positivity),
    mul_le_mul_of_nonneg_right (mass_low q)
      (mul_nonneg (show 0 ≤ (rad a:ℝ) by positivity) (line_pos hq a)),
    mul_le_mul_of_nonneg_left (line_mul hq a) (sq_nonneg (side n:ℝ))]

end Diagonal
end Height
end Plaquette
