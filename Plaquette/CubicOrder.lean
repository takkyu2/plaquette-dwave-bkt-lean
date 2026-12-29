module

public import Plaquette.StarCost
public import Plaquette.BulkOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Uniform order in the physical grand canonical state throughout the stated low-temperature region. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Crystal
open Tensor Local Plaquette.Lattice Mirror
set_option synthInstance.maxSize 4096


variable {n d M : ℕ}


variable (hd : 0 < d) (hn : 64 + 2*n ≤ 70) {g β : ℝ}

theorem sharp_score (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ)) (hb : 0 < β)
    (hc : 1/200 ≤ β*g^2) :
    distribution n d 64 g β (network hd hn).gain - (∑ e, (network hd hn).trialGain e) ≤
      4096*jj * strengths n d g β + (2635 + 1008.64*n - 504*jj)*volume n d := by
  let G := network hd hn
  have hk := G.cold hg.le hb hc
  have h₁ := sum_le_sum (s := univ) fun x _ =>
    inner_price G (by omega) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hk hg.le hi x
  have h₂ := outer_price G hd (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun a x _ => negative_step x a) hk hg.le hi
  simp only [sum_sub_distrib,sum_add_distrib,← Finset.mul_sum,sum_const,card_univ,nsmul_eq_mul] at h₁
  rw [← actual hd hn,← to_strengths hd hn,Net.gain,map_sum,← sum_sub_distrib]
  change (∑ e, score G g β e) ≤ 4096*jj * (∑ x, blockEnergy G g β x) + _
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  unfold volume at *
  unfold inRod at h₁
  unfold outRod at h₂
  linarith only [h₁,h₂]

include hd hn in
theorem moment_floor (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ)) (hb : 0 < β)
    (hc : 1/200 ≤ β*g^2) :
    0.074*volume n d ≤ strengths n d g β := by
  have hv := volume_pos n d
  apply le_of_mul_le_mul_left _ (show 0 < jj by linarith only [jj_range.1])
  have hu : (n:ℝ) ≤ 3 := by exact_mod_cast (show n ≤ 3 by omega)
  linarith only [hv,mul_le_mul_of_nonneg_right hu hv.le,sharp_score hd hn hg hi hb hc,score_min hd hn hg hi hb hc,
    mul_le_mul_of_nonneg_right jj_range.1.le hv.le]

theorem order_margin (hl : 128 ≤ d) (he : Even d)
    (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ)) (hb : 0 < β)
    (hc : 1/200 ≤ β*g^2) {x y : Grid 3 d} (hne : x ≠ y) :
    0.00507 ≤ dCorr g β x y :=
  pairs_from_moment hl he hg hi hb hc (moment_floor (by omega) (by decide) hg hi hb hc) hne

/-- Pair correlation lower bounds and extensive two-particle density-matrix order in the 3D 64-square crystal at positive temperature. -/
theorem cubic_order (hl : 128 ≤ d) (he : Even d)
    (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ)) (hb : 0 < β)
    (hc : 1/200 ≤ β*g^2) {x y : Grid 3 d} (hne : x ≠ y) :
    1/200 < distribution 3 d 64 g β (totalPair 64 x * (totalPair 64 y)ᵀ) :=
  lt_of_lt_of_le (by norm_num : (1:ℝ)/200 < 0.00507) (order_margin hl he hg hi hb hc hne)

end Crystal
end Plaquette
