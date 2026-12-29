module

public import Plaquette.LightEconomy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The inverse transform of the lazy walk and the walk powers on the torus. -/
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

def back (h : ℝ → ℝ) (x : Grid n d) : ℝ :=
  (∑ k : Grid n d, h (speed k)*C (phase k x))/vol n d

theorem back_one (x : Grid n d) : back (fun _ => 1) x = if x = 0 then 1 else 0 := by
  have hv := (vol_pos n d).ne'
  simp only [back,one_mul,phase_symm _ x,sum_C]
  split
  · exact div_self hv
  exact zero_div _

theorem back_sub (f g : ℝ → ℝ) (x : Grid n d) :
    back (fun z => f z - g z) x = back f x - back g x := by
  simp only [back,sub_mul,sum_sub_distrib,sub_div]

variable [NeZero n]

theorem back_total (f : ℝ → ℝ) : ∑ x : Grid n d, back f x = f 1 := by
  have hv := (vol_pos n d).ne'
  rw [show ∑ x : Grid n d, back f x =
      (∑ k, f (speed k) * ∑ x, C (phase k x))/vol n d by
    simp only [back,← sum_div,mul_sum]; rw [sum_comm]]
  simp only [sum_C,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true,speed_origin]
  exact mul_div_cancel_right₀ _ hv

theorem back_inc (f : ℝ → ℝ) (x : Grid n d) :
    back (fun z => f z * z) x = average (back f) x := by
  have he (k : Grid n d) : C (phase k x) * speed k =
      (∑ a, (C (phase k (step a x)) + C (phase k (previous a x)))) / (2*n) :=
    (mul_comm _ _).trans (average_wave k x false).symm
  simp only [average,back,← add_div,← sum_div,← sum_add_distrib,← mul_add]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun a k =>
    f (speed k) * (C (phase k (step a x)) + C (phase k (previous a x)))),
    div_right_comm]
  simp only [← mul_sum]
  congr 1
  rw [sum_div]
  apply sum_congr rfl
  intro k _
  rw [mul_assoc,mul_comm (speed k),he,mul_div_assoc]

theorem back_pow_nn (m : ℕ) (x : Grid n d) : 0 ≤ back (fun z => z^m) x := by
  induction m generalizing x with
  | zero => simp only [pow_zero,back_one]; split <;> norm_num
  | succ m ih =>
    simp only [pow_succ,back_inc (fun z => z^m),average]
    exact div_nonneg (sum_nonneg fun a _ => add_nonneg (ih _) (ih _)) (by positivity)

omit [NeZero n] in
theorem back_roll (m : ℕ) (x : Grid n d) :
    back (fun z => window z*z^m) x =
      (back (fun z => z^m) x + back (fun z => z^(m+1)) x)/2 := by
  have hh (z : ℝ) : window z * z^m = (z^m + z^(m+1))/2 := by
    rw [window,pow_succ];ring
  simp only [back,hh,div_mul_eq_mul_div,add_mul,← sum_div,sum_add_distrib]
  ring

theorem back_roll_nn (m : ℕ) (x : Grid n d) : 0 ≤ back (fun z => window z*z^m) x := by
  rw [back_roll]
  exact div_nonneg (add_nonneg (back_pow_nn _ _) (back_pow_nn _ _)) (by norm_num)

theorem back_window_nn (x : Grid n d) : 0 ≤ back window x := by
  simpa using back_roll_nn 0 x

theorem back_window : ∑ x : Grid n d, |back window x| = 1 := by
  simp only [abs_of_nonneg (back_window_nn _),back_total]
  norm_num [window]

theorem back_shift (x : Grid n d) :
    back window x = ((if x = 0 then 1 else 0) +
      average (fun y => if y = 0 then 1 else 0) x)/2 := by
  have he := back_roll 0 x
  simp only [pow_zero,mul_one,zero_add,pow_one,back_one] at he
  rw [he]
  have h := back_inc (fun _ => 1) x
  simp only [one_mul] at h
  rw [h,show back (fun _ => 1) = (fun y : Grid n d => if y = 0 then 1 else 0) from funext back_one]

end Light
end Crystal
end Plaquette
