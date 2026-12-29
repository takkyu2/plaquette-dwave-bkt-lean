module

public import Plaquette.LogAccess
public import Plaquette.PadTotal
public import Plaquette.RecallBand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! Equal-time dipole bound throughout the exponential distance window. -/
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

theorem power_limit {ι : Type} [Fintype ι] {w : ι → ℝ} (hw : Time.mass w ≤ 2) : power w ≤ 4 := by
  have hh (i : ι) (_ : i ∈ univ) : w i ^ 2 ≤ |w i| * 2 := by
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_left ((single_le_sum
      (f := fun i => |w i|) (fun j _ => abs_nonneg _) (mem_univ i)).trans hw) (abs_nonneg _)
  refine (sum_le_sum hh).trans ?_
  rw [← Finset.sum_mul]
  unfold Time.mass at hw
  linarith only [hw]

theorem cold_enough (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ)) (hc : 1/200 ≤ β*g^2) : 20000 ≤ β := by
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hg)
  have hs := pow_le_pow_left₀ hg.le hi 2
  norm_num at hs
  linarith only [hs,hc]

theorem heat_remainder (he : Even d) (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ))
    (ha : Access x y k) (hc : effort k ≤ β*g^2) :
    plain g β (atomAt x - atomAt y) ≤
      cross hd hn g β (atomAt x - atomAt y) (atomAt x - atomAt y) + 0.00218 := by
  have hlo := (effort_one _).trans hc
  have hc' : 1/200 ≤ β*g^2 := by linarith only [hlo]
  have hb := cold_enough hg hi hc'
  have ht : thermal hd hn g β (atomAt x - atomAt y) ≤ 0.002172 := by
    apply le_of_mul_le_mul_left _ (show 0 < β*g^2 by linarith only [hlo])
    linarith only [hc,thermal_inequality hd hn he hg hi hb (dipole_cost ha)]
  have hw := mass_sub_points x y
  have hs := smoothed hd hn hg hi (by linarith only [hb]) hc' (atomAt x - atomAt y)
  have hy := pow_le_pow_left₀ hg.le hi 2
  norm_num at hy
  linarith only [hs,ht,hy,recall_bound hd hn hg hi hb hw,
    mul_le_mul_of_nonneg_left (power_limit hw) (sq_nonneg g)]

include hd hn in
theorem variance_price (he : Even d) (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ))
    (ha : Access x y k) (hc : effort k ≤ β*g^2) :
    (∑ z, plain g β (atomAt (x+z) - atomAt (y+z))) ≤ 0.12058 * volume 2 d := by
  have hc' : 1/200 ≤ β*g^2 := by linarith only [hc,effort_one k]
  have hv := all_budget hd hn he hg hi (cold_enough hg hi hc') hc' x y
  have ht := sum_le_sum (s := univ) fun z _ => heat_remainder hd hn he hg hi (ha.shift z) hc
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ] at ht
  unfold volume at *
  linarith only [ht,hv]

end Sheet

end Crystal
end Plaquette
