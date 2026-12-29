module

public import Plaquette.ToneMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

/-! Telescoping the two regimes gives a uniform angular error without any logarithmic loss. -/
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


def tank (n r j : ℕ) := (side n:ℝ)^2 / (side n + 2*r*((j-1:ℕ):ℝ))
def fee (n r j : ℕ) := tank n r j - tank n r (j+1)

theorem tank_pos (n r j : ℕ) : 0 ≤ tank n r j := by unfold tank;positivity
theorem tank_start (n r : ℕ) : tank n r 0 = side n := by
  have hp := Lpos n
  rw [tank,Nat.zero_sub,Nat.cast_zero,mul_zero,add_zero,sq,mul_div_cancel_right₀ _ hp.ne']

theorem fee_pos (n r j : ℕ) : 0 ≤ fee n r j := by
  have h := Lpos n
  rw [fee,tank,tank]
  refine sub_nonneg.mpr (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
  exact add_le_add_right (mul_le_mul_of_nonneg_left (by exact_mod_cast (show j-1 ≤ j+1-1 by omega))
    (by positivity)) _

theorem shift_tank {L r x f : ℝ} (hl : 0 < L) (hr : 0 ≤ r) (hx : 0 ≤ x) (hp : 0 ≤ f)
    (h₁ : 2*f ≤ r) (h₂ : 8*r*x^2*f ≤ L^2) :
    (L+2*r*x)^2 * f ≤ 2*r*L^2 := by
  rcases le_total (2*r*x) L with h|h
  · refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (show L+2*r*x ≤ 2*L by linarith) 2) hp) ?_
    linarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg L)]
  refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (show L+2*r*x ≤ 4*r*x by linarith) 2) hp) ?_
  linarith only [mul_le_mul_of_nonneg_left h₂ hr]

theorem shift_fee {a b : Coord n} (hb : rad b ≤ rad a) (ha : rad a ≠ 0)
    (q : Coord n) : shiftCost a b q ≤ fee n (rad a) (rad q) := by
  by_cases hq : q = 0
  · subst q
    simpa [shiftCost] using fee_pos n (rad a) (rad (0:Coord n))
  have h := shift_tank (Lpos n) (by positivity) (by positivity) (shift_pos a b q)
    (shift_low a b q hb ha) (shift_high a b q)
  have hn : 1 ≤ rad q := Nat.one_le_iff_ne_zero.mpr (rad_ne hq)
  have ht := Lpos n
  rw [fee,tank,tank,Nat.add_sub_cancel]
  have he : (side n:ℝ)+2*rad a*((rad q-1:ℕ):ℝ) ≤ (side n:ℝ)+2*rad a*rad q :=
    add_le_add_right (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le (rad q) 1)
      (by positivity)) _
  have hf := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he (show 0 ≤ (side n:ℝ)+2*rad a*rad q by positivity))
      (shift_pos a b q)
  field_simp
  rw [Nat.cast_sub hn,Nat.cast_one] at hf ⊢
  linarith only [hf,h]

theorem fee_sum (n r : ℕ) : (∑ q : Coord n, fee n r q.val) ≤ side n := by
  rw [by_value (n:=n) (fee n r)]
  unfold fee
  rw [sum_range_sub',tank_start]
  exact sub_le_self _ (tank_pos ..)

end Diagonal
end Height
end Plaquette
