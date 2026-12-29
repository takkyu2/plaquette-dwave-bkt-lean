module

public import Plaquette.RimeWidth
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Quantitative one-row estimates for the rescaled probe. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Surface
namespace Tide
open Crystal Crystal.Canopy
open Crystal.Flow (length length_pos)
set_option synthInstance.maxSize 4096
variable {g β u w b V : ℝ} {n d R m : ℕ}

variable {T : Type} [Fintype T] {U : Rose.Pair T} {D t : ℝ} (h : Row n d t w)
include h

theorem Row.block (hp : Canopy.price (Rose.tint U) D * t ≤ 1/3000)
    {P : ℝ} (hc : 0 ≤ P) (hl : ∀ i, P * ∑ t, ‖Rose.tint (attenuate U) i t‖ ≤ (1/100)/2) :
    BlockPrice (attenuate U) P D (1/100) 1 w n d := by
  refine ⟨⟨by norm_num,hc,h.pos,?_,hl,?_⟩,radii.1,radii.2,zero_le_one⟩
  · nlinarith only [h.small,sq_nonneg (w-1)]
  rw [attenuate_price,← h.price,amplitude]
  linarith only [mul_le_mul_of_nonneg_right hp (sq_nonneg w),sq_nonneg w]

theorem Row.signal [DecidableEq T] {φ : Rose.Form (Grid n d × T)}
    (hs : 0.029 ≤ Rose.signal φ U ∨
      (0.0007 ≤ Rose.signal φ U ∧ 1000 ≤ t*length d^(n-2))) :
    threshold + 2*(Real.exp 4 * (1/100)^2 * (w*w)) ≤ Rose.signal φ (attenuate U) := by
  have he : Real.exp 4 ≤ (2.72:ℝ)^4 := by
    rw [show (4:ℝ) = (↑(4:ℕ):ℝ)*1 by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith only [Real.exp_one_lt_d9]) _
  rw [attenuate_signal,threshold,amplitude]
  rcases hs with hs | ⟨hs,hl⟩
  · linarith only [hs,h.small,mul_le_mul_of_nonneg_right he (sq_nonneg w)]
  have hw : w^2 ≤ 2/10^18 := by
    linarith only [h.exact_scale,mul_le_mul_of_nonneg_left hl (sq_nonneg w)]
  linarith only [hs,hw,mul_le_mul_of_nonneg_right he (sq_nonneg w)]

theorem Row.force (ht : 0 < t) (hb : 0 < β) (h₁ : β*g^2 ≤ 160*t) {f : ℝ}
    (hc : threshold^2 ≤ β*f*Rose.ceilingRate (1/100) 1*(w*w)) :
    1/10^44*g^2*length d^(n-2) ≤ f := by
  let K := Rose.ceilingRate (1/100) 1
  have hk : 0 < K := rate_value.1
  have hw := h.pos
  have h₂ : β*g^2*K ≤ 160*t*200 := mul_le_mul h₁ rate_value.2 hk.le (by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < β*K*(w*w)*(5*10^14*t) by positivity)
  calc
    _ = β*g^2*K/10^44 := by
      linear_combination β*g^2*K/10^44 * h.exact_scale
    _ ≤ threshold^2*(5*10^14*t) := by
      unfold threshold
      linarith only [h₂,ht]
    _ ≤ _ := (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 5*10^14*t)).trans_eq
      (by unfold K; ring)

end Tide
end Surface
end Plaquette
