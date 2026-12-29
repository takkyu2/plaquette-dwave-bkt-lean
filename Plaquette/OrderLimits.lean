module

public import Plaquette.UniformSum
public import Plaquette.GroundMean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Fixed-coupling thermodynamic liminf and the normalized ground projection. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Crystal
open Tensor Local Plaquette.Lattice Mirror
set_option synthInstance.maxSize 4096


variable {n d M : ℕ}


open Filter Topology Time

variable {g β : ℝ}

theorem cubic_bounds (hl : 128 ≤ d) (he : Even d) (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ))
    (hb : 0 < β) (hc : 1/200 ≤ β*g^2) {x y : Grid 3 d} (hne : x ≠ y) :
    dCorr g β x y ∈ Set.Icc (0.00507:ℝ) 1 := by
  refine ⟨order_margin hl he hg hi hb hc hne,?_⟩
  have ht := (abs_le.mp (transfer (by omega) (by decide) hg.le hb hc hne)).2
  have hh := ((distribution_law (by omega) (by decide) g β).bound _).trans
    (product_le (moment_norm x) (moment_norm y))
  change |transverseCorr g β x y| ≤ _ at hh
  have hu := mul_le_mul_of_nonneg_left (abs_le.mp hh).2
    (show 0 ≤ Net.weightD by linarith only [Net.weight_range.1])
  norm_num at hi
  linarith only [ht,hi,hu,Net.weight_range.2]

theorem zero_corr (hl : 128 ≤ d) (he : Even d) (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ))
    {x y : Grid 3 d} (hne : x ≠ y) :
    let v := groundMean (generator_sym (by omega : 0 < d) (by decide : 64+2*3 ≤ 70) g)
      (totalPair 64 x * (totalPair 64 y)ᵀ)
    Tendsto (fun β => dCorr g β x y) atTop (𝓝 v) ∧ v ∈ Set.Icc (0.00507:ℝ) 1 := by
  have ht := zero_temperature (generator_sym (by omega : 0 < d) (by decide : 64+2*3 ≤ 70) g)
    (totalPair 64 x * (totalPair 64 y)ᵀ)
  refine ⟨ht,isClosed_Icc.mem_of_tendsto ht ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (1/200/g^2)] with β hb hc
  exact cubic_bounds hl he hg hi hb ((div_le_iff₀ (sq_pos_of_pos hg)).mp hc) hne

abbrev PeriodicCells := (m : ℕ) → Grid 3 (2*m)

theorem physical_liminf (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ)) (hb : 0 < β)
    (hc : 1/200 ≤ β*g^2) (x y : PeriodicCells) (hne : ∀ᶠ m in atTop, x m ≠ y m) :
    1/200 < liminf (fun m => dCorr g β (x m) (y m)) atTop := by
  have he : ∀ᶠ m in atTop, dCorr g β (x m) (y m) ∈ Set.Icc (0.00507:ℝ) 1 := by
    filter_upwards [eventually_ge_atTop (64:ℕ),hne] with m hm hh
    exact cubic_bounds (by omega) (even_two_mul _) hg hi hb hc hh
  exact lt_of_lt_of_le (by norm_num : (1:ℝ)/200 < 0.00507) (le_liminf_of_le
    (isBoundedUnder_of_eventually_le (he.mono (fun _ h => h.2))).isCoboundedUnder_ge
    (he.mono (fun _ h => h.1)))

theorem ground_liminf (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ))
    (x y : PeriodicCells) (hne : ∀ᶠ m in atTop, x m ≠ y m) :
    1/200 < liminf (fun m => liminf (fun β => dCorr g β (x m) (y m)) atTop) atTop := by
  have he : ∀ᶠ m in atTop,
      liminf (fun β => dCorr g β (x m) (y m)) atTop ∈ Set.Icc (0.00507:ℝ) 1 := by
    filter_upwards [eventually_ge_atTop (64:ℕ),hne] with m hm hh
    have hv := zero_corr (by omega) (even_two_mul _) hg hi hh
    rw [hv.1.liminf_eq]
    exact hv.2
  exact lt_of_lt_of_le (by norm_num : (1:ℝ)/200 < 0.00507) (le_liminf_of_le
    (isBoundedUnder_of_eventually_le (he.mono (fun _ h => h.2))).isCoboundedUnder_ge
    (he.mono (fun _ h => h.1)))

end Crystal
end Plaquette
