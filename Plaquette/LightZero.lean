module

public import Plaquette.LightRates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Extraction of a positive zero mode in any finite box satisfying the two spectral inequalities. -/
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

abbrev Table (n d : ℕ) := Grid n d → Grid n d → ℝ
def floorTemp (n d : ℕ) := 10^16 * (1 + tempCost n d)

theorem floor_high (n d : ℕ) : 10^16 ≤ floorTemp n d := by
  unfold floorTemp tempCost
  split <;> linarith only [Sheet.effort_one (d+1)]

variable [NeZero n] {B G J E : Table n d} {Y Q D : Mode n d → ℝ} {b : ℝ}
  (hn : 2 ≤ n) (hu : n ≤ 3) (hd : 10^24 ≤ d)
  (hb : floorTemp n d ≤ b)
  (hq : Admits Q E) (he : ∀ x y, |E x y| ≤ 0.000001)

include hn hu hd hb hq he
theorem midpoint_price
    (hj : ∀ t, 0 ≤ spectral J t) (hi : ∀ x, J x x ≤ 1)
    (hc : ∀ t : Mode n d, t.1 ≠ 0 → b * Y t ≤
      1000000 * Q t + 0.000001 * b * spectral J t) :
    mass mask Y ≤ 0.000002 * vol n d := by
  have hm := midpoint_mix hc
  have hs := mass_cap hj
  rw [spectral_one] at hs
  have hs' : mass mask (spectral J) ≤ vol n d :=
    hs.trans ((sum_le_sum fun x _ => hi x).trans_eq (by
      rw [sum_const,card_univ,nsmul_eq_mul,mul_one]))
  have ht := thermal_price hq he hn hu (by omega)
  have hp : 0 < b := lt_of_lt_of_le (by norm_num) ((floor_high n d).trans hb)
  unfold floorTemp at hb
  apply le_of_mul_le_mul_left _ hp
  linarith only [hm,ht,mul_le_mul_of_nonneg_left hs' hp.le,
    mul_le_mul_of_nonneg_right hb (vol_pos n d).le,mul_pos hp (vol_pos n d),vol_pos n d]

theorem masked_price
    (hj : ∀ t, 0 ≤ spectral J t) (hi : ∀ x, J x x ≤ 1)
    (hc : ∀ t : Mode n d, t.1 ≠ 0 → b * Y t ≤
      1000000 * Q t + 0.000001 * b * spectral J t)
    (hw : ∀ t : Mode n d, t.1 ≠ 0 →
      (8*0.62)*energyRate t*(spectral B t - Y t) ≤ D t + (4*0.62^2)*energyRate t^2*Q t)
    (hg : ∀ x y, |G x y - B x y| ≤ 0.00001) :
    mass mask (spectral G) ≤ (∑ t, pay t * D t)/(8*0.62) +
      (0.831*0.62/8 + 0.00009) * vol n d := by
  have hm := midpoint_price hn hu hd hb hq he hj hi hc
  have hs := quantum_mix (C:=fun t => spectral B t - Y t) hw
  rw [mass_sub] at hs
  have ht := quantum_price hq he hn hu hd
  have ha := mass_le (P:=G) (Q:=B) back_mask_norm (by norm_num) hg
  rw [div_eq_mul_inv]
  norm_num only [show ((8:ℝ)*0.62)⁻¹ = 25/124 by norm_num]
  linarith only [hm,hs,ht,ha,vol_pos n d]

theorem zero_mode
    (hj : ∀ t, 0 ≤ spectral J t) (hi : ∀ x, J x x ≤ 1)
    (hc : ∀ t : Mode n d, t.1 ≠ 0 → b * Y t ≤
      1000000 * Q t + 0.000001 * b * spectral J t)
    (hw : ∀ t : Mode n d, t.1 ≠ 0 →
      (8*0.62)*energyRate t*(spectral B t - Y t) ≤ D t + (4*0.62^2)*energyRate t^2*Q t)
    (hg : ∀ x y, |G x y - B x y| ≤ 0.00001)
    (hl : (∑ t, pay t * D t)/(8*0.62) +
      (0.831*0.62/8 + 0.00099) * vol n d ≤ mass window (spectral G)) :
    0.0009 * vol n d ^ 2 ≤ ∑ x, ∑ y, G x y := by
  have hm := masked_price hn hu hd hb hq he hj hi hc hw hg
  have ht : 0.0009 * vol n d ≤ (∑ x, ∑ y, G x y)/vol n d := by
    rw [← missing_zero]
    linarith only [hm,hl]
  rw [le_div_iff₀ (vol_pos _ _)] at ht
  rw [sq,← mul_assoc]
  exact ht

end Light
end Crystal
end Plaquette
