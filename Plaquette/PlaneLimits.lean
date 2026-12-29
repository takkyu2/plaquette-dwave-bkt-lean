module

public import Plaquette.MeanFill
public import Plaquette.PlanarOrder
public import Plaquette.OrderLimits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Finite-box and thermodynamic order in the cold plane. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Crystal
open Tensor Local Plaquette.Lattice Mirror
set_option synthInstance.maxSize 4096


variable {n d M : ℕ}


open Time Filter Topology Sheet
variable {g β : ℝ}

theorem planar_bounds {k : ℕ} (hl : 0 < d) (he : Even d) (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ))
    {x y : Grid 2 d} (hne : x ≠ y) (ha : Access x y k) (hc : effort k ≤ β*g^2) :
    dCorr g β x y ∈ Set.Icc (0.01105:ℝ) 1 := by
  refine ⟨planar_order hl he hg hi hne ha hc,?_⟩
  have hc' : 1/200 ≤ β*g^2 := by linarith only [hc,effort_one k]
  have hb : 0 < β := by linarith only [cold_enough hg hi hc']
  have ht := (abs_le.mp (transfer (by omega) (by decide) hg.le hb hc' hne)).2
  have hh := ((distribution_law (by omega) (by decide) g β).bound _).trans
    (product_le (moment_norm x) (moment_norm y))
  change |transverseCorr g β x y| ≤ _ at hh
  have hu := mul_le_mul_of_nonneg_left (abs_le.mp hh).2
    (show 0 ≤ Net.weightD by linarith only [Net.weight_range.1])
  norm_num at hi
  linarith only [ht,hi,hu,Net.weight_range.2]

theorem planar_zero (hl : 0 < d) (he : Even d) (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ))
    {x y : Grid 2 d} (hne : x ≠ y) :
    let v := Time.bottom (generator_sym (by omega : 0 < d) (by decide : 64+2*2 ≤ 70) g)
      (totalPair 64 x * (totalPair 64 y)ᵀ)
    Tendsto (fun β => dCorr g β x y) atTop (𝓝 v) ∧ v ∈ Set.Icc (0.01105:ℝ) 1 := by
  have ht := zero_temperature (generator_sym (by omega : 0 < d) (by decide : 64+2*2 ≤ 70) g)
    (totalPair 64 x * (totalPair 64 y)ᵀ)
  refine ⟨ht,isClosed_Icc.mem_of_tendsto ht ?_⟩
  filter_upwards [eventually_ge_atTop (effort (d+1)/g^2)] with β hc
  exact planar_bounds hl he hg hi hne (.inl le_rfl) ((div_le_iff₀ (sq_pos_of_pos hg)).mp hc)


abbrev PlaneCells := (m : ℕ) → Grid 2 (2*m)

theorem planar_joint {ι : Type} {f : Filter ι} [f.NeBot] (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ))
    {r : ℕ} {m : ι → ℕ} {t : ι → ℝ} (hm : Tendsto m f atTop) (ht : Tendsto t f atTop)
    (x y : (i : ι) → Grid 2 (2*m i))
    (hne : ∀ᶠ i in f, x i ≠ y i ∧ Route (x i) r (y i)) :
    0.011 < liminf (fun i => dCorr g (t i) (x i) (y i)) f := by
  have he : ∀ᶠ i in f, dCorr g (t i) (x i) (y i) ∈ Set.Icc (0.01105:ℝ) 1 := by
    filter_upwards [hm.eventually (eventually_gt_atTop 0),
      ht.eventually (eventually_ge_atTop (effort r/g^2)),hne] with i hm' ht' hh
    exact planar_bounds (by omega) (even_two_mul _) hg hi hh.1 (.inr hh.2)
      ((div_le_iff₀ (sq_pos_of_pos hg)).mp ht')
  exact lt_of_lt_of_le (by norm_num : (0.011:ℝ) < 0.01105) (le_liminf_of_le
    (isBoundedUnder_of_eventually_le (he.mono (fun _ h => h.2))).isCoboundedUnder_ge
    (he.mono (fun _ h => h.1)))

theorem planar_ground_liminf (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ))
    (x y : PlaneCells) (hne : ∀ᶠ m in atTop, x m ≠ y m) :
    0.011 < liminf (fun m => liminf (fun β => dCorr g β (x m) (y m)) atTop) atTop := by
  have he : ∀ᶠ m in atTop,
      liminf (fun β => dCorr g β (x m) (y m)) atTop ∈ Set.Icc (0.01105:ℝ) 1 := by
    filter_upwards [eventually_ge_atTop (1:ℕ),hne] with m hm hh
    have hv := planar_zero (by omega) (even_two_mul _) hg hi hh
    rw [hv.1.liminf_eq]
    exact hv.2
  exact lt_of_lt_of_le (by norm_num : (0.011:ℝ) < 0.01105) (le_liminf_of_le
    (isBoundedUnder_of_eventually_le (he.mono (fun _ h => h.2))).isCoboundedUnder_ge
    (he.mono (fun _ h => h.1)))

end Crystal
end Plaquette
