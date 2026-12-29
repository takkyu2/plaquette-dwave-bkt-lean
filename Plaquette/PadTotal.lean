module

public import Plaquette.MixedForm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! Summed fluctuation bound uniform in separation, coupling, volume, and inverse temperature. -/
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


variable {k : ℕ}

theorem single_budget (he : Even d) (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ)) (hb : 20000 ≤ β)
    (hc : 1/200 ≤ β*g^2) (x y : Board d) (hk : k ≤ d) :
    cross hd hn g β (splitPad x y k - splitPad x y (k+1))
        (splitPad x y k + splitPad x y (k+1)) ≤ 0.051 * (2.829 * allowance k) := by
  apply filtered hd hn he hg hi hb hc (admit_step x y hk)
    (mul_nonneg (by norm_num) (allowance_pos k))
  linarith only [safe hk,sq_nonneg (allowance k),
    mul_le_mul_of_nonneg_left (split_breadth x y k) (expend_pos d k).le]

theorem fluctuations_end (g β : ℝ) (x y : Board d) :
    fluctuations hd hn g β x y (d+1) = 0 := by
  unfold fluctuations
  apply sum_eq_zero
  intro z _
  rw [cross_bracket,shifted,splitPad,pad_last (x+z) (y+z),sub_self]
  simp [bracket]

theorem all_budget (he : Even d) (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ)) (hb : 20000 ≤ β)
    (hc : 1/200 ≤ β*g^2) (x y : Board d) :
    (∑ z, cross hd hn g β (atomAt (x+z) - atomAt (y+z)) (atomAt (x+z) - atomAt (y+z))) ≤
        0.1184 * volume 2 d := by
  have hh (k : ℕ) (hk : k ∈ range (d+1)) :
      fluctuations hd hn g β x y k - fluctuations hd hn g β x y (k+1) ≤
        volume 2 d * (0.051 * (2.829 * allowance k)) := by
    have hu := mem_range.mp hk
    rw [fluct_step _ _ _ _ _ _ (by omega)]
    refine (sum_le_sum fun z _ => single_budget hd hn he hg hi hb hc (x+z) (y+z)
      (by omega)).trans ?_
    rw [sum_const,nsmul_eq_mul,card_univ]
    exact le_rfl
  have ht := sum_le_sum hh
  rw [sum_range_sub',fluctuations_end,sub_zero,← Finset.mul_sum,← Finset.mul_sum,
    ← Finset.mul_sum] at ht
  simp only [fluctuations,shifted,splitPad,pad_zero] at ht
  linarith only [ht,mul_le_mul_of_nonneg_left (spend (d+1)) (volume_pos 2 d).le,volume_pos 2 d]

end Sheet

end Crystal
end Plaquette
