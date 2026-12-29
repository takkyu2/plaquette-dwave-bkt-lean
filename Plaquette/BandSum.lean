module

public import Plaquette.GreenCap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The dyadic sum at positive derivative order. A telescoping majorant keeps the distance factor without an annulus convention. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Height
open Tensor

variable {n : ℕ}

theorem sum_cut {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) {j k : ℕ} (hk : 1 ≤ k)
    (f : ℕ → ℝ)
    (h : ∀ i < j, (spanR i:ℝ)^k*|f i| ≤ C)
    (hz : ∀ i < j, 35*(spanR i:ℝ) < D → f i = 0) :
    D^k * |∑ i ∈ range j, f i| ≤ 2*C*35^k := by
  let p (i : ℕ) := min (35^k) (D^k/(spanR i:ℝ)^k)
  have hp (i : ℕ) : 2 * (D^k/(spanR (i+1):ℝ)^k) ≤ D^k/(spanR i:ℝ)^k := by
    have hs : 0 < (spanR i:ℝ) := by exact_mod_cast span_pos i
    have hl : 2 ≤ (2:ℝ)^k := by
      simpa only [pow_one] using pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hk
    rw [span_next,Nat.cast_mul,Nat.cast_ofNat,mul_pow]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hl (pow_nonneg hD k)]
  have h₁ (i : ℕ) (hi : i ∈ range j) : D^k*|f i| ≤ 2*C*(p i-p (i+1)) := by
    have hs : 0 < (spanR i:ℝ) := by exact_mod_cast span_pos i
    obtain hd|hd := lt_or_ge (35*(spanR i:ℝ)) D
    · rw [hz i (mem_range.mp hi) hd,abs_zero,mul_zero]
      exact mul_nonneg (by positivity) (sub_nonneg.mpr (min_le_min_left _
        (by linarith only [hp i,show 0 ≤ D^k/(spanR (i+1):ℝ)^k by positivity])))
    have hu : D^k/(spanR i:ℝ)^k ≤ 35^k := by
      rw [div_le_iff₀ (by positivity),← mul_pow]
      exact pow_le_pow_left₀ hD hd _
    have hx : D^k*|f i| ≤ C * (D^k/(spanR i:ℝ)^k) := by
      rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right (h i (mem_range.mp hi)) (pow_nonneg hD k)]
    unfold p
    rw [min_eq_right hu]
    linarith only [hx, mul_le_mul_of_nonneg_left (hp i) hC, mul_le_mul_of_nonneg_left
      (min_le_right (35^k) (D^k/(spanR (i+1):ℝ)^k)) hC]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) (pow_nonneg hD k)).trans ?_
  rw [Finset.mul_sum]
  refine (sum_le_sum h₁).trans ?_
  rw [← Finset.mul_sum,sum_range_sub']
  exact mul_le_mul_of_nonneg_left ((sub_le_self _ (show 0 ≤ p j by unfold p; positivity)).trans
    (min_le_left ..)) (by positivity)

end Height
end Plaquette
