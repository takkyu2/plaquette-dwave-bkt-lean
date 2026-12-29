module

public import Plaquette.LightPowers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The negative channel is bounded by its zeroth and second moments alone. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crystal
namespace Light
open Filter Topology Real

theorem minus_eq {x : ℝ} (h : |x| ≤ 1) : minus x = window x * scale x := by
  rcases (abs_le.mp h).2.eq_or_lt with rfl|hs
  · simp [minus,weight,scale]
  have hp : 0 < scale x := sqrt_pos.mpr (sub_pos.mpr hs)
  rw [minus,weight,← scale_sq h]
  field_simp

theorem cap_minus {x : ℝ} (h : |x| ≤ 1) :
    minus x + minus (-x) ≤ 1-5*x^2/8 := by
  have hn : |-x| ≤ 1 := by rwa [abs_neg]
  have hu := scale_sq h
  have hv := scale_sq hn
  rw [minus_eq h,minus_eq hn,window,window]
  let p := scale x * scale (-x)
  let r := (scale x + scale (-x))/2
  have ha : p^2 = 1-x^2 := by simp only [p,mul_pow,hu,hv];ring
  have hb : p ≤ 1-x^2/2 := by nlinarith only [ha,sq_nonneg (p-1)]
  have hr : r^2 ≤ 1-x^2/4 := by unfold r; unfold p at hb; linarith only [hu,hv,hb]
  have he : (1+x)/2 * scale x + (1 + -x)/2 * scale (-x) = p*r := by
    unfold p r
    linarith only [congrArg (fun t => t*scale x) hv,congrArg (fun t => t*scale (-x)) hu]
  have ht : (p*r)^2 ≤ (1-5*x^2/8)^2 := by
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left hr (sq_nonneg p)).trans ?_
    rw [ha]
    nlinarith only [sq_nonneg (x^2)]
  rw [he]
  nlinarith only [ht,ha,sq_nonneg p]


end Light
end Crystal
end Plaquette
