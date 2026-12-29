module

public import Plaquette.LengthScale
public import Plaquette.Polarize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! Local persistence from the time mean and the spatially averaged moment. -/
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
variable (hd : 0 < d) (hn : 64 + 2*n ≤ 70)


def retained (g β : ℝ) (x : Grid n d) :=
  timePair (generator n d 64 g) β (shots g) (localTest hd hn g x) (localTest hd hn g x)

def raw (g β : ℝ) (x y : Grid n d) :=
  distribution n d 64 g β (localTest hd hn g x * localTest hd hn g y)

theorem retained_price (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ)) (hc : 1/200 ≤ β*g^2)
    (x : Grid n d) :
    |responseQ hd hn g β (shots g) (atomAt x) - retained hd hn g β x| ≤ 1/10^7 := by
  have hx := response_price hd hn hg.le hi (shots_many hg hi) (shots_short hg hi hc)
    (by rw [mass_point]; norm_num : Time.mass (atomAt x) ≤ 2)
  rw [probes,mix_point] at hx
  exact hx

theorem retained_affine (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ)) (hb : 0 < β)
    (hc : 1/200 ≤ β*g^2) (x : Grid n d) :
    (1042 * transverseCorr g β x x - 6.626)/1200 ≤ retained hd hn g β x := by
  have hh := mean_min (generator_sym hd hn g) (shots_pos hg hi) hb (localTest_tr hd hn g x)
  rw [show Time.state (generator n d 64 g) β = distribution n d 64 g β from rfl] at hh
  have hp := test_price hd hn hg hi hb hc x
  have hn' := nonneg_of_mul_nonneg_right ((double_pos hd hn g hb x).trans hp)
    (sq_pos_of_pos hg)
  have he := (abs_le.mp (equal_error hd hn hg.le hi β x x)).1
  have hl := mul_le_mul_of_nonneg_right (shots_range hg hi).2 hn'
  norm_num at hi
  unfold retained
  linarith only [he,hh,mul_le_mul_of_nonneg_left hp
    (by positivity : 0 ≤ 80*(shots g:ℝ)),hl,hi,hn']

theorem retained_uniform (he : Even d) (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ)) (hb : 0 < β)
    (hc : 1/200 ≤ β*g^2) (ha : 0.074 * volume n d ≤ strengths n d g β)
    (x : Grid n d) : 0.05869 ≤ retained hd hn g β x := by
  have hx (y : Grid n d) :
      1042 * transverseCorr g β y y ≤ 1200 * retained hd hn g β x + 6.627 := by
    have hq := (abs_le.mp (retained_price hd hn hg hi hc x)).2
    rw [response_value hd hn he hg (shots_fit hg hi hc) x y] at hq
    linarith only [hq,(abs_le.mp (retained_price hd hn hg hi hc y)).1,
      retained_affine hd hn hg hi hb hc y]
  have hv := sum_le_sum (s := univ) fun y _ => hx y
  rw [← Finset.mul_sum,sum_const,nsmul_eq_mul,card_univ] at hv
  change 1042 * strengths n d g β ≤ volume n d * _ at hv
  apply le_of_mul_le_mul_left _ (volume_pos n d)
  linarith only [ha,hv,volume_pos n d]

theorem point_floor (he : Even d) (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ)) (hb : 0 < β)
    (hc : 1/200 ≤ β*g^2) (ha : 0.074 * volume n d ≤ strengths n d g β)
    (x : Grid n d) : 0.0433 ≤ 2 * retained hd hn g β x - raw hd hn g β x x := by
  have hu := retained_uniform hd hn he hg hi hb hc ha x
  have ht := retained_affine hd hn hg hi hb hc x
  have hr := (abs_le.mp (equal_error hd hn hg.le hi β x x)).2
  norm_num at hi
  unfold raw
  linarith only [hu,ht,hr,hi]

end Crystal
end Plaquette
