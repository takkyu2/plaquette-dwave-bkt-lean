module

public import Plaquette.BrookCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Match the cubic, quadratic, tail and quotient estimates on distinct powers of the box side. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Brook
open Filter Topology Metric MeasureTheory Cloud
open scoped Interval
variable {f g v u : ℝ → ℂ} {F G : ℂ → ℂ} {x y z c : ℂ} {k n : ℕ}
  {R M A B S T D C d a b t r h p q l : ℝ}

variable {H : ℝ}

theorem minor (hH : 1 ≤ H) {i : ℕ} (hi : 0 < i) : H ≤ H^i := by
  simpa only [pow_one] using pow_le_pow_right₀ hH (show 1 ≤ i from hi)

theorem span (hH : 2 ≤ H) (hR : 0 < R)
    (ha : 2/R < H) (hb : 1024*M/R^3 ≤ H) (hc : 32*M/R^2 ≤ H) :
    Span (R/H^10) (M*H^200) (1/H^80) (1/H^112) := by
  have hh : 1 ≤ H := by linarith
  have hp : 0 < H := by linarith
  refine ⟨by positivity,?_,?_,?_,?_,?_⟩
  · exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hh (by decide))
  · have ht := ha.trans_le (minor hh (i:=70) (by decide))
    field_simp at ht ⊢
    linarith
  · exact (div_le_self (by norm_num : (0:ℝ) ≤ 1) (one_le_pow₀ hh)).trans
      (by linarith [Real.pi_gt_three])
  · have ht := hb.trans (minor hh (i:=10) (by decide))
    field_simp at ht ⊢
    linarith
  have ht := hc.trans (minor hh (i:=4) (by decide))
  field_simp at ht ⊢
  linarith

theorem pay (hH : 2 ≤ H) (hA : 0 < A)
    (hh : 3*(8+2*C)/A ≤ H) :
    bill (1/H^200) (C/H^200) (1/H^80) ≤ 1/H^5*(1/H^112/3*A) := by
  have ht : 1 ≤ H := by linarith
  have hp : 0 < H := by linarith
  calc
    _ ≤ (8+2*C)/H^120 := by
      unfold bill
      rw [add_div,show 2*(C/H^200)/(1/H^80) = 2*C/H^120 by field_simp,
        ← mul_div_assoc,mul_one]
      exact add_le_add_left (div_le_div_of_nonneg_left (by norm_num)
        (by positivity) (pow_le_pow_right₀ ht (by decide))) _
    _ ≤ _ := by
      have he := hh.trans (minor ht (i:=3) (by decide))
      field_simp at he ⊢
      linarith

theorem rate (hH : 2 ≤ H) (hR : 0 < R) (hb : 0 ≤ B)
    (hh : 8*B/R+4*(1+B) ≤ H) :
    drift B (1/H^5) (R/H^10) (1/H^80) ≤ 1/H^4 := by
  have ht : 1 ≤ H := by linarith
  have hp : 0 < H := by linarith
  calc
    _ = (8*B/R)/H^70 + (4*(1+B))/H^5 := by unfold drift;field_simp;ring
    _ ≤ (8*B/R+4*(1+B))/H^5 := by
      rw [add_div]
      exact add_le_add_left (div_le_div_of_nonneg_left (by positivity)
        (by positivity) (pow_le_pow_right₀ ht (by decide))) _
    _ ≤ H/H^5 := by gcongr
    _ = _ := by field_simp

end Brook
end Plaquette
