module

public import Plaquette.TideGain
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! A numerical lower bound with the exact spatial and temperature powers. -/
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

def threshold : ℝ := 4/10^20

theorem rate_value :
    0 < Rose.ceilingRate (1/100) 1 ∧ Rose.ceilingRate (1/100) 1 ≤ 200 := by
  norm_num [Rose.ceilingRate,Rose.rate,Rose.spanPrice,Rose.allowance,Rose.overhead]

theorem Budget.force (h : Budget n d u g β R m w) (hn : 2 ≤ n) (hu : 0 < u)
    (hb : 0 < β) {f : ℝ}
    (hc : threshold^2 * R ≤ β*f*Rose.ceilingRate (1/100) 1*(w*w)) :
    1/10^44*g^2*length d^(n-2) ≤ f := by
  let K := Rose.ceilingRate (1/100) 1
  let t := (m:ℝ)*u*g^2
  have ht : 0 < t := by unfold t;linarith only [h.atLeast]
  have hk : 0 < K := rate_value.1
  have hw := h.positive
  have he : w^2*(5*10^14*t)*length d^(n-2) = 1 := by
    unfold t
    rw [h.price,factor hn]
    have hl := length_pos d
    field_simp
  have h₁ : β*g^2 ≤ 160*R*t := by
    have ha := mul_le_mul_of_nonneg_right ((div_le_iff₀ hu).mp h.upper) (sq_nonneg g)
    rw [Nat.cast_mul] at ha
    unfold t
    linarith only [ha]
  have h₂ : β*g^2*K ≤ 160*R*t*200 :=
    mul_le_mul h₁ rate_value.2 hk.le (by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < β*K*(w*w)*(5*10^14*t) by positivity)
  calc
    _ = β*g^2*K/10^44 := by
      linear_combination β*g^2*K/10^44 * he
    _ ≤ threshold^2*R*(5*10^14*t) := by
      unfold threshold
      linarith only [h₂,show 0 ≤ (R:ℝ)*t by positivity]
    _ ≤ _ := (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 5*10^14*t)).trans_eq
      (by unfold K; ring)

end Tide
end Surface
end Plaquette
