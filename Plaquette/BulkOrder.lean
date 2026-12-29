module

public import Plaquette.PointCost
public import Plaquette.Correlation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! Order at all separations from a lower bound on a single volume average. -/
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


theorem transverse_from_moment (hl : 128 ≤ d) (he : Even d)
    (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ)) (hb : 0 < β)
    (hc : 1/200 ≤ β*g^2) (ha : 0.074 * volume 3 d ≤ strengths 3 d g β)
    (x y : Grid 3 d) : 0.0216 ≤ transverseCorr g β x y := by
  have hd' : 0 < d := by omega
  have hn' : 64 + 2*3 ≤ 70 := by decide
  have hp := cross_floor (generator_sym hd' hn' g) (shots_pos hg hi) (shots_fit hg hi hc)
    (localTest_tr hd' hn' g x) (localTest_tr hd' hn' g y)
  let A := localTest hd' hn' g
  let X := A x - A y
  let D := timePair (generator 3 d 64 g) β (shots g) X X
  change 2 * retained hd' hn' g β x - raw hd' hn' g β x x +
    (2 * retained hd' hn' g β y - raw hd' hn' g β y y) - D ≤
    2 * raw hd' hn' g β x y at hp
  have hs : D ≤ 0.043201 := by
    have ht := (abs_le.mp (response_price hd' hn' hg.le hi (shots_many hg hi)
      (shots_short hg hi hc) (mass_sub_points x y))).1
    rw [probes,mix_sub_points] at ht
    change responseQ hd' hn' g β (shots g) (atomAt x - atomAt y) - D ≥ _ at ht
    linarith only [ht,difference_price (h3 := hd') hl he hg hi hc x y]
  have hx := point_floor hd' hn' he hg hi hb hc ha x
  have hy := point_floor hd' hn' he hg hi hb hc ha y
  have hr : raw hd' hn' g β x y - transverseCorr g β x y ≤ 71000*g :=
    (abs_le.mp (equal_error hd' hn' hg.le hi β x y)).2
  norm_num at hi
  linarith only [hp,hs,hx,hy,hr,hi]

theorem pairs_from_moment (hl : 128 ≤ d) (he : Even d)
    (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ)) (hb : 0 < β)
    (hc : 1/200 ≤ β*g^2) (ha : 0.074 * volume 3 d ≤ strengths 3 d g β)
    {x y : Grid 3 d} (hne : x ≠ y) : 0.00507 ≤ dCorr g β x y := by
  have hh := transfer (by omega : 0 < d) (by decide) hg.le hb hc hne
  have hq := mul_le_mul Net.weight_range.1.le
    (transverse_from_moment hl he hg hi hb hc ha x y)
    (by norm_num) (by linarith only [Net.weight_range.1])
  norm_num at hi
  linarith only [hi,(abs_le.mp hh).1,hq]

theorem cubic_pairs (hl : 128 ≤ d) (he : Even d)
    (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ)) (hb : 0 < β)
    (hc : 1 ≤ β*g^2) {x y : Grid 3 d} (hne : x ≠ y) :
    1/200 < distribution 3 d 64 g β (totalPair 64 x * (totalPair 64 y)ᵀ) :=
  lt_of_lt_of_le (by norm_num : (1:ℝ)/200 < 0.00507)
    (pairs_from_moment hl he hg hi hb (by linarith only [hc])
      (transverse_bound (by omega) (by decide) hg hi hb hc) hne)


end Crystal
end Plaquette
