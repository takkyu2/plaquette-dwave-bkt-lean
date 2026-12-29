module

public import Plaquette.CrestPeak
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Eliminate the nearest opposite-parity maximum without any spectral gap assumption for the interacting crystal. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Crest
open Real
variable {N : ℕ} {j k i : ℤ} {f : ℤ → ℝ} {a b c : ℝ}

theorem adjacent (hb : 0 < b) (ha : 0 ≤ a) (hc : c ≤ exp 20 * b)
    (hx : b ^ 2 ≤ 64*a*(c+b)) : b ≤ exp 40*a := by
  apply le_of_mul_le_mul_right _ hb
  have he : 128 ≤ exp 20 := by
    have ht := Real.pow_div_factorial_le_exp 20 (by norm_num) 2
    norm_num [Nat.factorial] at ht
    linarith
  rw [show (40:ℝ)=20+20 by norm_num,exp_add]
  have hh : 64*(exp 20 + 1) ≤ exp 20 * exp 20 := by nlinarith
  linarith [mul_le_mul_of_nonneg_left hc ha,mul_le_mul_of_nonneg_right hh (mul_nonneg ha hb.le)]

theorem Peak.outward (h : Peak f k j) (hd : |(i:ℝ)-k| ≤ |(j:ℝ)-k| + 1) : f i ≤ exp 20 * f j := by
  refine (h.2 i).trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) h.1.le)
  linarith

theorem Peak.short (h : Peak f k j) (hp : 0 < f k)
    (hd : k-1 ≤ j ∧ j ≤ k+1) (hu : Charge.Ladder.smoothness f N)
    (hk : (N:ℝ)/4 ≤ k) (hK : (N:ℝ)/4 ≤ (N:ℝ)-k) : f j ≤ exp 40 * f k := by
  have hj : j=k ∨ j=k+1 ∨ j=k-1 := by omega
  rcases hj with rfl|rfl|rfl
  · exact le_mul_of_one_le_left hp.le (one_le_exp_iff.mpr (by norm_num))
  · refine adjacent (c:=f (k+1+1)) h.1 hp.le (h.outward ?_) ?_
    · push_cast
      rw [show (k:ℝ)+1-k = 1 by ring,show (k:ℝ)+1+1-k = 2 by ring]
      norm_num
    simpa only [add_sub_cancel_right] using hu.1 (k+1) (by push_cast;linarith)
  refine adjacent (c:=f (k-1-1)) h.1 hp.le (h.outward ?_) ?_
  · push_cast
    rw [show (k:ℝ)-1-k = -1 by ring,show (k:ℝ)-1-1-k = -2 by ring]
    norm_num
  simpa only [sub_add_cancel] using hu.2 (k-1) (by push_cast;linarith)

end Crest
end Plaquette
