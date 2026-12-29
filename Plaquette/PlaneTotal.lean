module

public import Plaquette.PlaneThermal
public import Plaquette.CubicOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! Extensive planar moment and a positive pair correlation in a box-independent window. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Crystal
open Tensor Local Plaquette.Lattice Mirror
set_option synthInstance.maxSize 4096


variable {n d M : ℕ}


open Surface
variable {N : ℕ} {g β : ℝ}


open Time
variable (hd : 0 < d) (hn : 64 + 2*2 ≤ 70)

open Time.Band
namespace Sheet


variable {k : ℕ} {x y : Board d}

include hd hn in
theorem plane_floor (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ)) (hb : 0 < β)
    (hc : 1 ≤ β*g^2) : 0.1074*volume 2 d ≤ strengths 2 d g β := by
  have hc' : 1/200 ≤ β*g^2 := by linarith only [hc]
  have hv := volume_pos 2 d
  have he := (network hd hn).cold_trial (size_exact 2 d 64) hg hi hb hc'
  rw [actual,piece_size] at he
  have hl : -(45 * volume 2 d) ≤ distribution 2 d 64 g β (network hd hn).gain -
      ∑ e, (network hd hn).trialGain e := by
    apply le_of_mul_le_mul_left _ (show 0 < β*g^2 by positivity)
    linarith only [he,mul_le_mul_of_nonneg_right hc hv.le,hv]
  have hu := sharp_score hd hn hg hi hb hc'
  rw [Nat.cast_ofNat] at hu
  apply le_of_mul_le_mul_left _ (show 0 < jj by linarith only [jj_range.1])
  linarith only [hv,hl,hu,mul_le_mul_of_nonneg_right jj_range.1.le hv.le]

include hd hn in
theorem dipole_id (g β : ℝ) (x y : Board d) :
    plain g β (atomAt x - atomAt y) =
      transverseCorr g β x x + transverseCorr g β y y - 2*transverseCorr g β x y := by
  have he := (distribution_law hd hn g β).tr (moment x * moment y)
  rw [transpose_mul,moment_tr,moment_tr] at he
  rw [plain,mix_sub_points,sub_mul,mul_sub,mul_sub,map_sub,map_sub,map_sub,he]
  unfold transverseCorr
  ring

theorem translated (g β : ℝ) (x : Board d) :
    (∑ z, transverseCorr g β (x+z) (x+z)) = strengths 2 d g β :=
  Equiv.sum_comp (Equiv.addLeft x) (fun z => transverseCorr g β z z)

include hd hn in
theorem transverse_total (he : Even d) (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ))
    (ha : Access x y k) (hc : effort k ≤ β*g^2) :
    0.0471 * volume 2 d ≤ ∑ z, transverseCorr g β (x+z) (y+z) := by
  have ht := variance_price hd hn he hg hi ha hc
  have hf := plane_floor hd hn hg hi
    (by linarith only [cold_enough hg hi (by linarith only [hc,effort_one k] : 1/200 ≤ β*g^2)])
    ((effort_one k).trans hc)
  simp only [dipole_id hd hn,sum_sub_distrib,sum_add_distrib,translated,← Finset.mul_sum] at ht
  linarith only [ht,hf,volume_pos 2 d]

include hd hn in
theorem electron_total (he : Even d) (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ))
    (hne : x ≠ y) (ha : Access x y k) (hc : effort k ≤ β*g^2) :
    0.01105 * volume 2 d ≤ ∑ z, dCorr g β (x+z) (y+z) := by
  have hc' : 1/200 ≤ β*g^2 := by linarith only [hc,effort_one k]
  have hb : 0 < β := by linarith only [cold_enough hg hi hc']
  have ht := sum_le_sum (s := univ) fun z _ =>
    (abs_le.mp (transfer hd hn hg.le hb hc' (show x+z ≠ y+z from fun eq => hne (add_right_cancel eq)))).1
  rw [sum_const,nsmul_eq_mul,card_univ,sum_sub_distrib,← Finset.mul_sum] at ht
  have hv := volume_pos 2 d
  have hp := mul_le_mul Net.weight_range.1.le (transverse_total hd hn he hg hi ha hc)
    (by positivity) (by linarith only [Net.weight_range.1])
  norm_num at hi
  unfold volume at *
  linarith only [ht,hp,hv,mul_le_mul_of_nonneg_right hi hv.le]

end Sheet

end Crystal
end Plaquette
