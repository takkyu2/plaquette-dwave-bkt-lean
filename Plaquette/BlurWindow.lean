module

public import Plaquette.BlurRates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Positive weight at every fixed spatial resolution once the inverse temperature is large enough. -/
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

namespace Blur
variable {k : ℕ} {x : ℝ}

variable [NeZero n] {B G J E : Table n d} {Y Q D : Mode n d → ℝ} {b : ℝ}
  (hn : 2 ≤ n) (hu : n ≤ 3) (hd : 10^24 ≤ d)
  (hb : threshold k ≤ b)
  (hq : Admits Q E) (he : ∀ x y, |E x y| ≤ 0.000001)

include hb hq he
theorem midpoint_price
    (hj : ∀ t, 0 ≤ spectral J t) (hi : ∀ x, J x x ≤ 1)
    (hc : ∀ t : Mode n d, t.1 ≠ 0 → b * Y t ≤
      1000000 * Q t + 0.000001 * b * spectral J t) :
    mass (band k) Y ≤ 0.000002 * vol n d := by
  have hm := midpoint_mix k hc
  have hs := mass_cap hj
  rw [spectral_one] at hs
  have hs' : mass (band k) (spectral J) ≤ vol n d :=
    (le_trans (sum_le_sum fun t _ => mul_le_mul_of_nonneg_right (cost_cap k t) (hj t)) hs).trans ((sum_le_sum fun x _ => hi x).trans_eq (by
      rw [sum_const,card_univ,nsmul_eq_mul,mul_one]))
  have ht := thermal_price hq he k
  have hp : 0 < b := lt_of_lt_of_le (by norm_num) ((threshold_ge k).trans hb)
  unfold threshold at hb
  apply le_of_mul_le_mul_left _ hp
  linarith only [hm,ht,mul_le_mul_of_nonneg_left hs' hp.le,
    mul_le_mul_of_nonneg_right hb (vol_pos n d).le,mul_pos hp (vol_pos n d),vol_pos n d]

include hn hu hd
variable (hdn : ∀ t, 0 ≤ D t) (hqn : ∀ t, 0 ≤ Q t)
include hdn hqn
theorem masked_price
    (hj : ∀ t, 0 ≤ spectral J t) (hi : ∀ x, J x x ≤ 1)
    (hc : ∀ t : Mode n d, t.1 ≠ 0 → b * Y t ≤
      1000000 * Q t + 0.000001 * b * spectral J t)
    (hw : ∀ t : Mode n d, t.1 ≠ 0 →
      (8*0.62)*energyRate t*(spectral B t - Y t) ≤ D t + (4*0.62^2)*energyRate t^2*Q t)
    (hg : ∀ x y, |G x y - B x y| ≤ 0.00001) :
    mass (band k) (spectral G) ≤ (∑ t, pay t * D t)/(8*0.62) +
      (0.831*0.62/8 + 0.00009) * vol n d := by
  have hm := midpoint_price hb hq he hj hi hc
  have hs := quantum k (C:=fun t => spectral B t - Y t) hdn hqn hw
  rw [mass_sub] at hs
  have ht := quantum_price hq he hn hu hd
  have ha := mass_le (P:=G) (Q:=B) (back_band_norm k) (by norm_num) hg
  rw [div_eq_mul_inv]
  norm_num only [show ((8:ℝ)*0.62)⁻¹ = 25/124 by norm_num]
  linarith only [hm,hs,ht,ha,vol_pos n d]

theorem low_mode
    (hj : ∀ t, 0 ≤ spectral J t) (hi : ∀ x, J x x ≤ 1)
    (hc : ∀ t : Mode n d, t.1 ≠ 0 → b * Y t ≤
      1000000 * Q t + 0.000001 * b * spectral J t)
    (hw : ∀ t : Mode n d, t.1 ≠ 0 →
      (8*0.62)*energyRate t*(spectral B t - Y t) ≤ D t + (4*0.62^2)*energyRate t^2*Q t)
    (hg : ∀ x y, |G x y - B x y| ≤ 0.00001)
    (hl : (∑ t, pay t * D t)/(8*0.62) +
      (0.831*0.62/8 + 0.00099) * vol n d ≤ mass window (spectral G)) :
    0.0009 * vol n d ≤ mass (low k) (spectral G) := by
  have hm := masked_price hn hu hd hb hq he hdn hqn hj hi hc hw hg
  have ht : mass (band k) (spectral G) =
      mass window (spectral G) - mass (low k) (spectral G) := by
    simp only [mass,band,cost,sub_div,sub_mul,sum_sub_distrib]
  linarith only [hm,hl,ht]

end Blur

end Light
end Crystal
end Plaquette
