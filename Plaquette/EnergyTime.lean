module

public import Plaquette.CellTest
public import Plaquette.TimeCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The local corrected spin retains a finite amount of slow
spectral weight, on times of order the inverse exchange energy. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Crystal
open Tensor Local Plaquette.Lattice Mirror
set_option synthInstance.maxSize 4096


variable {n d M : ℕ}


variable (hd : 0 < d) (hn : 64 + 2*n ≤ 70) {g β t : ℝ}

include hd hn in
theorem generator_sym (g : ℝ) : (generator n d 64 g).IsSymm := by
  have he := ((network hd hn).ham_sym g).eq
  rw [network_ham,transpose_add,transpose_smul,transpose_one] at he
  exact add_right_cancel he

include hd hn in
theorem distribution_law (g β : ℝ) : Law (distribution n d 64 g β) :=
  Time.law (generator_sym hd hn g) _

theorem test_cap (hg : 0 ≤ g) (hi : g ≤ 10^(-18:ℤ)) (x : Grid n d) :
    ‖localTest hd hn g x‖ ≤ 0.501 := by
  have h := norm_sub_le (localTest hd hn g x - moment x) (-moment x)
  rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at h
  norm_num at hi
  linarith only [h,moment_norm x,test_norm hd hn hg x,hi]

theorem double_pos (g : ℝ) (hb : 0 < β) (x : Grid n d) :
    0 ≤ distribution n d 64 g β (double (generator n d 64 g) (localTest hd hn g x)) :=
  Time.positive_double (generator_sym hd hn g) hb (localTest_tr _ _ _ _)

theorem equal_error (hg : 0 ≤ g) (hi : g ≤ 10^(-18:ℤ)) (β : ℝ) (x y : Grid n d) :
    |distribution n d 64 g β (localTest hd hn g x * localTest hd hn g y) -
      transverseCorr g β x y| ≤ 71000*g := by
  rw [transverseCorr,← map_sub,show localTest hd hn g x * localTest hd hn g y - moment x * moment y =
    (localTest hd hn g x - moment x) * localTest hd hn g y +
      moment x * (localTest hd hn g y - moment y) by rw [sub_mul,mul_sub]; abel]
  refine ((distribution_law hd hn g β).bound _).trans
    ((plus_cap (product_le (test_norm hd hn hg x) (test_cap hd hn hg hi y))
      (product_le (moment_norm x) (test_norm hd hn hg y))).trans ?_)
  linarith only [hg]

def slow (g β t : ℝ) (x y : Grid n d) :=
  Time.pair (generator n d 64 g) β t (localTest hd hn g x) (localTest hd hn g y)

theorem local_time (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ)) (hb : 0 < β)
    (hc : 1/200 ≤ β*g^2) (ht : 0 ≤ t) (x : Grid n d) :
    transverseCorr g β x x - 71000*g - t/2 * g^2 * (158 * transverseCorr g β x x + 6.625)
      ≤ slow hd hn g β t x x := by
  have he := (abs_le.mp (equal_error hd hn hg.le hi β x x)).1
  have hh := Time.loss (generator_sym hd hn g) (localTest_tr hd hn g x) β t
  rw [show Time.state (generator n d 64 g) β = distribution n d 64 g β from rfl] at hh
  rw [slow]
  linarith only [he,hh,mul_le_mul_of_nonneg_left (test_price hd hn hg hi hb hc x)
    (by positivity : 0 ≤ t/2)]

theorem persistence (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ)) (hb : 0 < β)
    (hc : 1 ≤ β*g^2) (ht : 0 ≤ t) (hu : t*g^2 ≤ 0.005) :
    0.028 * volume n d ≤ ∑ x, slow hd hn g β t x x := by
  have hv := transverse_bound hd hn hg hi hb hc
  refine le_trans ?_ (sum_le_sum fun x _ =>
    local_time hd hn hg hi hb (by linarith only [hc]) ht x)
  have hh : (∑ x : Grid n d, transverseCorr g β x x) = strengths n d g β := rfl
  simp only [sum_sub_distrib,← Finset.mul_sum,hh,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
  unfold volume at *
  have hp := volume_pos n d
  unfold volume at hp
  norm_num at hi
  linarith only [mul_le_mul_of_nonneg_right hi hp.le,mul_le_mul_of_nonneg_right hu hp.le,
    mul_le_mul_of_nonneg_left hv (show 0 ≤ 1-t/2*g^2*158 by linarith only [hu]),hp]

end Crystal
end Plaquette
