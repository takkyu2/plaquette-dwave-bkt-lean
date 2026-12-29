module

public import Plaquette.SqGreen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The tail at a scale up to the diameter, including the inverse on the smallest nonzero mode. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Height
open Tensor

variable {n : ℕ}

def cutoff (n j : ℕ) (x : ℝ) := min (vol n) |x⁻¹| * halfP x j

theorem cutoff_smooth (n j : ℕ) : Smooth (cutoff n j) j (vol n) := by
  intro x hx
  rw [cutoff,abs_mul,abs_of_nonneg (le_min (vol_pos n).le (abs_nonneg _)),
    halfP,abs_of_nonneg (pow_nonneg (zoom hx j).1.1 _)]
  exact mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_nonneg (zoom hx j).1.1 _)

theorem clipped (i : Site n) : min (vol n) |(freq i)⁻¹| = (freq i)⁻¹ := by
  rw [abs_of_nonneg (inv_nonneg.mpr (show 0 ≤ freq i from (level_band i).1))]
  by_cases h : freq i = 0
  · rw [h,_root_.inv_zero,min_eq_right (vol_pos n).le]
  apply min_eq_right
  have hh : 0 < freq i := lt_of_le_of_ne (level_band i).1 (Ne.symm h)
  rw [← one_div,div_le_iff₀ hh]
  exact gap h

theorem tail_eq (n j : ℕ) : inverseL n * blur n j =
    kernel n (fun t => cutoff n j t * halfP t j) := by
  apply Matrix.ext_of_mulVec_single
  intro i
  apply coef_unique
  funext a
  rw [← mulVec_mulVec,inverseL,blur,coeff_at,coeff_at,coeff_at,cutoff,clipped]
  unfold halfP pass
  ring

theorem tail_bound {j : ℕ} (hr : spanR j ≤ side n) (hr' : side n ≤ 2*spanR j)
    {is : List Bool} (hk : is.length ≤ 10) (x y : Site n) :
    (spanR j:ℝ)^is.length * |derivs is ((inverseL n*blur n j) *ᵥ dot y) x| ≤
      1600*3^is.length := by
  have he := (cutoff_smooth n j).double (halfP_bound j) hr hk x y
  rw [← tail_eq,pow_add,mul_one] at he
  have hs : 0 < (spanR j:ℝ) := by exact_mod_cast span_pos j
  have hv : vol n ≤ (2*(spanR j:ℝ))^2 :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast hr') _
  have hh := mul_le_mul_of_nonneg_left hv
    (show 0 ≤ (400:ℝ)*3^is.length by positivity)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hs)
  linarith only [he,hh]

theorem deriv_zero (is : List Bool) : derivs is (0 : Face n) = 0 := by
  induction is with
  | nil => rfl
  | cons i is ih => rw [deriv_step,ih,mulVec_zero]

theorem deriv_one {is : List Bool} (hi : is ≠ []) : derivs is (1 : Face n) = 0 := by
  induction is with
  | nil => contradiction
  | cons i is ih =>
    rw [deriv_step]
    by_cases h : is = []
    · subst is
      funext x
      rw [deriv_nil,along_at]; simp
    rw [ih h,mulVec_zero]

theorem deriv_flat {is : List Bool} (hi : is ≠ []) (f : Face n) :
    derivs is (flat f) = derivs is f := by
  rw [flat,sub_eq_add_neg,← neg_smul,deriv_add,deriv_smul,deriv_one hi,smul_zero,add_zero]

theorem full_deriv {is : List Bool} (hi : is ≠ []) (j : ℕ) (f : Face n) :
    derivs is (inverseL n *ᵥ f) =
      derivs is ((inverseL n*blur n j) *ᵥ f) + ∑ i ∈ range j, derivs is (slice n i *ᵥ f) := by
  have he : inverseL n *ᵥ f = (inverseL n*blur n j) *ᵥ f + flat (early n j *ᵥ f) := by
    rw [← keeps,← mulVec_mulVec,sub_mulVec,one_mulVec,← mulVec_mulVec,mulVec_sub,
      green_right,sub_add_cancel]
  rw [he,deriv_add,deriv_flat hi,early,sum_mulVec,deriv_sum]

end Height
end Plaquette
