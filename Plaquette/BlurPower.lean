module

public import Plaquette.LightMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Mesoscopic spatial cutoff. Each additional step costs at most one in the thermal estimate. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crystal
namespace Light
open Filter Topology Real

open scoped ComplexConjugate
set_option synthInstance.maxSize 4096
variable {n d : ℕ}

namespace Blur
variable {k : ℕ} {x : ℝ}

def low (k : ℕ) (x : ℝ) := window x ^ (k+1)
def band (k : ℕ) (x : ℝ) := window x - low k x
def threshold (k : ℕ) := 10^16 * (1+(k:ℝ))

theorem threshold_ge (k : ℕ) : 10^16 ≤ threshold k := by
  unfold threshold; linarith only [Nat.cast_nonneg (α:=ℝ) k]

theorem range_window (hx : |x| ≤ 1) : 0 ≤ window x ∧ window x ≤ 1 := by
  unfold window; constructor <;> linarith only [(abs_le.mp hx).1,(abs_le.mp hx).2]

theorem low_step (k : ℕ) (x : ℝ) : low (k+1) x = (low k x + low k x*x)/2 := by
  rw [low,low,pow_succ _ (k+1),window]; ring

theorem low_nonneg (k : ℕ) (hx : |x| ≤ 1) : 0 ≤ low k x :=
  pow_nonneg (range_window hx).1 _

theorem low_cap (k : ℕ) (hx : |x| ≤ 1) : low k x ≤ window x := by
  obtain ⟨h₁,h₂⟩ := range_window hx
  rw [low,pow_succ']
  exact mul_le_of_le_one_right h₁ (pow_le_one₀ h₁ h₂)

theorem band_nn (k : ℕ) (hx : |x| ≤ 1) : 0 ≤ band k x :=
  sub_nonneg.mpr (low_cap k hx)

theorem band_cap (k : ℕ) (hx : |x| ≤ 1) : band k x ≤ mask x := by
  by_cases h : x = 1
  · norm_num [h,band,low,mask,window]
  rw [mask,ite_eq_right h,band]
  exact sub_le_self _ (low_nonneg _ hx)

theorem band_rate (k : ℕ) (hx : |x| ≤ 1) : band k x * heat x ≤ k := by
  by_cases he : x = 1
  · simp [he,heat]
  have hp : 0 < 1-x := sub_pos.mpr (lt_of_le_of_ne (abs_le.mp hx).2 he)
  rw [heat,← div_eq_mul_inv,div_le_iff₀ hp]
  induction k with
  | zero => simp [band,low]
  | succ k ih =>
    have h₁ := (low_cap k hx).trans (range_window hx).2
    rw [band,low_step,Nat.cast_succ]
    rw [band] at ih
    linarith only [ih,mul_le_mul_of_nonneg_right h₁ hp.le,hp]

theorem back_low_step [NeZero n] (k : ℕ) (x : Grid n d) :
    back (low (k+1)) x = (back (low k) x + average (back (low k)) x)/2 := by
  rw [← back_inc]
  simp only [back,low_step,div_mul_eq_mul_div,add_mul,← sum_div,sum_add_distrib]
  ring

variable [NeZero n]

theorem back_low_nn (k : ℕ) (x : Grid n d) : 0 ≤ back (low k) x := by
  induction k generalizing x with
  | zero => rw [show low 0 = window by funext z; simp [low]]; exact back_window_nn x
  | succ k ih =>
    rw [back_low_step,average]
    exact div_nonneg (add_nonneg (ih _) (div_nonneg (sum_nonneg fun _ _ =>
      add_nonneg (ih _) (ih _)) (by positivity))) (by norm_num)

theorem back_low_total (k n d : ℕ) [NeZero n] :
    ∑ x : Grid n d, back (low k) x = 1 := by
  rw [back_total]; norm_num [low,window]

theorem back_band_norm (k : ℕ) : ∑ x : Grid n d, |back (band k) x| ≤ 2 := by
  unfold band
  simp only [back_sub]
  refine (sum_le_sum fun x _ => abs_sub _ _).trans ?_
  rw [sum_add_distrib,back_window]
  simp only [abs_of_nonneg (back_low_nn _ _),back_low_total]; norm_num

end Blur

end Light
end Crystal
end Plaquette
