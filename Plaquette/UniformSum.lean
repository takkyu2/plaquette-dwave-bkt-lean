module

public import Plaquette.ElectronPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The extensive eigenvalue of the full grand canonical two-body density matrix. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Crystal
open Tensor Local Plaquette.Lattice Mirror
set_option synthInstance.maxSize 4096


variable {n d M : ℕ}


variable {g β : ℝ}

theorem cubic_sum (hl : 128 ≤ d) (he : Even d) (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ))
    (hb : 0 < β) (hc : 1/200 ≤ β*g^2) :
    volume 3 d * ((volume 3 d - 1)*0.00507) ≤ distribution 3 d 64 g β
      ((∑ x, totalPair 64 x) * (∑ x, totalPair 64 x)ᵀ) := by
  have hh (x y : Grid 3 d) :
      0.00507 - (if x = y then 0.00507 else 0) ≤ dCorr g β x y := by
    by_cases h : x = y
    · subst y
      rw [ite_eq_left rfl,sub_self]
      have hp := (distribution_law (by omega : 0 < d) (by decide : 64 + 2*3 ≤ 70)
        g β).square (totalPair 64 x)ᵀ
      rw [transpose_transpose] at hp
      exact hp
    · rw [ite_eq_right h,sub_zero]
      exact order_margin hl he hg hi hb hc h
  have ht := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := univ) fun y _ => hh x y
  simp only [sum_sub_distrib,sum_ite_eq,ite_true,mem_univ,sum_const,nsmul_eq_mul,
    card_univ,dCorr] at ht
  rw [transpose_sum,Matrix.sum_mul]
  simp only [Matrix.mul_sum,map_sum]
  unfold volume
  exact le_trans (by exact le_of_eq (by ring)) ht

theorem yang_order (hl : 128 ≤ d) (he : Even d) (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ))
    (hb : 0 < β) (hc : 1/200 ≤ β*g^2) :
    ∃ (ev : ℝ) (v : PairBasis 3 d → ℝ),
      512 * (volume 3 d - 1) * 0.00507 ≤ ev ∧
      v ⬝ᵥ v = 1 ∧ density 3 d g β *ᵥ v = ev • v := by
  have hm : Law (distribution 3 d 64 g β) :=
    distribution_law (by omega : 0 < d) (by decide : 64 + 2*3 ≤ 70) _ _
  have hs : (density 3 d g β).IsSymm := density_sym hm makePair
  refine large_mode hs (waveD 3 d) (by rw [wave_weight]; exact div_pos (volume_pos _ _) (by norm_num)) ?_
  rw [density,combine_form,wave_apply,wave_weight]
  exact le_trans (by exact le_of_eq (by ring)) (cubic_sum hl he hg hi hb hc)

end Crystal
end Plaquette
