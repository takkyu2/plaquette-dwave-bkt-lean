module

public import Plaquette.SectorHeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Chart bounds and the explicit small-field threshold for the displaced winding, including distances across the seam. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Height
open Tensor

variable {n : ℕ}

open Harmonic

theorem chart_band (a : Bool) (x : Site n) :
    Flux.chart a x ∈ Set.Ico (0:ℝ) 1 := by
  unfold Flux.chart
  exact ⟨by unfold side; positivity, (div_lt_one (Flux.side_pos _)).mpr (by
    exact_mod_cast (coord a x).val_lt)⟩

theorem drift_le (a : Bool) (x y : Site n) (m : Winding) :
    |drift x y m a| ≤ |(m a:ℝ)|+1 := by
  obtain ⟨hp,hu⟩ := chart_band a x
  obtain ⟨hp',hu'⟩ := chart_band a y
  exact (abs_add_le ..).trans
    (add_le_add le_rfl (abs_le.mpr ⟨by linarith,by linarith⟩))

theorem small_constant (a : Bool) (x y : Site n) (m : Winding)
    (hm : 100*(|(m a:ℝ)|+1) ≤ 3*side n) (z : Site n) :
    |constant n (drift x y m) a z| ≤ 3/100 := by
  rw [constant,abs_div,abs_of_pos (Flux.side_pos n),div_le_iff₀ (Flux.side_pos n)]
  linarith [drift_le a x y m]

theorem field_small (a : Bool) (x y : Site n) (m : Winding)
    (hm : 100*(|(m a:ℝ)|+1) ≤ 3*side n)
    (hr : x = y ∨ 13440000 ≤ R (x-y)) (z : Site n) :
    |field x y m a z| ≤ 33/100 := by
  rw [field_eq,Pi.add_apply,Pi.add_apply,slope,voltage,source,mulVec_sub,Pi.neg_apply]
  rcases hr with h|h
  · rw [h,sub_self,mulVec_zero,Pi.zero_apply,neg_zero,zero_add]
    linarith [small_constant a y y m hm z]
  rw [← abs_neg,neg_add,neg_neg]
  exact pair_field a h z (by rw [abs_neg]; exact small_constant a x y m hm z)

theorem energy_zero_winding (x y : Site n) :
    cost (field x y 0) ≤ 2 + 2688000*Real.log (1+(R (x-y):ℝ)) := by
  rw [field_cost]
  have hh (a : Bool) : drift x y 0 a ^ 2 ≤ 1 := by
    have h := drift_le a x y 0
    simpa using (sq_le_sq.mpr (show |drift x y 0 a| ≤ |(1:ℝ)| by simpa using h))
  rw [Fintype.sum_bool]
  linarith [hh true,hh false,resistance_upper x y]

end Height
end Plaquette
