module

public import Plaquette.GradMax
public import Plaquette.Radial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Integrating the first-derivative bound along two shortest legs gives a logarithmic upper bound. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Height
open Tensor

variable {n : ℕ}

theorem rad_neg (z : Coord n) : rad (-z) = rad z := by
  have h (x : Coord n) : rad (-x) ≤ rad x := by simpa [rad] using radial_triangle 0 x
  exact le_antisymm (h z) (by simpa using h (-z))

theorem R_neg (z : Site n) : R (-z) = R z := by simp [R,rad_neg]

theorem small_rad {t : ℕ} (ht : 2*t ≤ side n) : rad (t : Coord n) = t := by
  rw [rad,ZMod.val_natCast_of_lt (by unfold side at *; omega)]
  omega

theorem R_low (a : Bool) (x : Site n) : rad (coord a x) ≤ R x := by
  cases a
  · exact le_max_left ..
  exact le_max_right ..

theorem coord_mul (a : Bool) (k : ℕ) : coord (n:=n) a (k • step a) = (k:Coord n) := by
  cases a <;> simp [coord,step,nsmul_eq_mul]

theorem cost_step {x : Site n} (a : Bool) (k : ℕ) (hk : k ≤ R x) :
    |pole 0 (x+step a) - pole 0 x| ≤ 336000 * (1+(k:ℝ))⁻¹ := by
  rw [← along_at,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  have ht := slope_far a x 0
  rw [sub_zero] at ht
  exact (mul_le_mul_of_nonneg_right (add_le_add_right (by exact_mod_cast hk) _)
    (abs_nonneg _)).trans ht

theorem simple_log (k : ℕ) : (1+(k:ℝ))⁻¹ ≤
    2*(Real.log (1+((k:ℝ)+1))-Real.log (1+k)) := by
  have he := Real.log_le_sub_one_of_pos
    (show 0 < (1+(k:ℝ))/(1+(k+1)) by positivity)
  rw [Real.log_div (by positivity) (by positivity)] at he
  have hh : (1+(k:ℝ))⁻¹ ≤ 2*(1-(1+k)/(1+(k+1))) := by
    field_simp
    linarith
  linarith

theorem leg (a : Bool) (x : Site n) (hx : coord a x = 0)
    {k : ℕ} (hk : 2*k ≤ side n) :
    |pole 0 (x+k • step a) - pole 0 x| ≤ 672000 * Real.log (1+(k:ℝ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ht : k ≤ R (x+k • step a) := by
      refine le_trans ?_ (R_low a _)
      rw [coord_add,hx,zero_add,coord_mul,small_rad (by omega)]
    rw [add_smul,one_smul,← add_assoc,Nat.cast_succ]
    refine (abs_sub_le _ (pole 0 (x+k • step a)) _).trans ?_
    linarith [ih (by omega),cost_step a k ht,simple_log k]

theorem back_leg (a : Bool) (x : Site n) (hx : coord a x = 0)
    {k : ℕ} (hk : 2*k ≤ side n) :
    |pole 0 (x-k • step a) - pole 0 x| ≤ 672000 * Real.log (1+(k:ℝ)) := by
  rw [← reversal (x-k • step a),neg_sub,sub_eq_neg_add (k • step a) x,← reversal x]
  apply leg _ _ _ hk
  have hh : coord a (-x) = -coord a x := by cases a <;> rfl
  rw [hh,hx,neg_zero]

end Height
end Plaquette
