module

public import Plaquette.PeakLow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! The top eigenvalue diverges subextensively at the exponent determined by the twist law. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace PairScale
open Filter Topology Matrix
set_option synthInstance.maxSize 4096
variable {n k : ℕ} {a t : ℝ}


open Real
variable {r s : ℕ → ℝ}
def Bracket (n : ℕ) (t r : ℝ) :=
  (side n:ℝ)^(2-t)/1024 ≤ r ∧ r ≤ 8*(side n:ℝ)^(2-t)

theorem slope_bound (h : Bracket n t a) :
    |log a/log (side n) - (2-t)| ≤ log 1024/log (side n) := by
  have hl := length_pos n
  have hp := log_pos (show 1 < (side n:ℝ) by exact_mod_cast (show 1 < side n by unfold side;omega))
  have h₁ := log_le_log (by positivity) h.1
  have ha : 0 < a := lt_of_lt_of_le (by positivity) h.1
  have h₂ := log_le_log ha h.2
  rw [log_div (by positivity) (by positivity),log_rpow hl] at h₁
  rw [log_mul (by positivity) (by positivity),log_rpow hl] at h₂
  rw [show log a/log (side n) - (2-t) =
      (log a - (2-t) * log (side n))/log (side n) by field_simp,abs_div,abs_of_pos hp]
  refine div_le_div_of_nonneg_right (abs_le.mpr ?_) hp.le
  have hh := log_le_log (by norm_num : (0:ℝ)<8) (by norm_num : (8:ℝ) ≤ 1024)
  constructor <;> linarith

theorem length_limit : Tendsto (fun n => (side n:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 4)

theorem slope (hs : Tendsto s atTop (𝓝 t)) (h : ∀ᶠ n in atTop, Bracket n (s n) (r n)) :
    Tendsto (fun n => log (r n) / log (side n)) atTop (𝓝 (2-t)) := by
  have hp : Tendsto (fun n => log (r n)/log (side n) - (2-s n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
      (h.mono fun _ hn => slope_bound hn)
      ((tendsto_const_nhds (x:=log 1024)).div_atTop (tendsto_log_atTop.comp length_limit))
  simpa only [sub_add_cancel,zero_add] using hp.add (tendsto_const_nhds (x:=2) |>.sub hs)

theorem growth (hs : ∀ᶠ n in atTop, s n ≤ 1) (h : ∀ᶠ n in atTop, Bracket n (s n) (r n)) :
    Tendsto r atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (length_limit.atTop_div_const (by norm_num : (0:ℝ)<1024))
  filter_upwards [hs,h] with n hn hh
  exact (div_le_div_of_nonneg_right (volume_lower hn n) (by norm_num)).trans hh.1

theorem subextensive (ht : 0 < t) (hs : Tendsto s atTop (𝓝 t))
    (h : ∀ᶠ n in atTop, |r n| ≤ 8*(side n:ℝ)^(2-s n)) :
    Tendsto (fun n => r n/(side n:ℝ)^2) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have h₀ : Tendsto (fun n => 8*(side n:ℝ)^(-(t/2))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (half_pos ht)).comp length_limit).const_mul 8
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ h₀
  filter_upwards [hs.eventually (lt_mem_nhds (half_lt_self ht)),h] with n hn hh
  have hx := length_pos n
  rw [Function.comp_apply,abs_div,abs_of_pos (by positivity : 0 < (side n:ℝ)^2),div_le_iff₀ (by positivity)]
  refine hh.trans ?_
  rw [mul_assoc,← Real.rpow_two (side n:ℝ),← Real.rpow_add hx]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (length_one _) (by linarith)) (by norm_num)

end PairScale
end Plaquette
