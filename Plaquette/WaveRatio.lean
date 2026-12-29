module

public import Plaquette.WaveSpec
public import Plaquette.SwellBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! The logarithmic slope is uniform even when the endpoints and labels vary with volume. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace SpinWave
open Filter Topology PairLimit Height
set_option synthInstance.maxSize 4096


open Real
variable {K s : ℝ} {d : ℕ}

theorem Power.pos (h : Power K d s) : 0 < s :=
  lt_of_lt_of_le (by positivity) h.1

theorem Power.bound (h : Power K d s) (hK : 0 < K) : |s| ≤ 1 := by
  have he : 0 ≤ eta K := by unfold eta;positivity
  rw [abs_of_pos h.pos]
  have hx := rpow_le_one_of_one_le_of_nonpos
    (show (1:ℝ) ≤ 1+d by simp) (neg_nonpos.mpr he)
  linarith only [h.2,hx]

theorem Power.logarithm (h : Power K d s) :
    |-log s - log (1+(d:ℝ))*eta K| ≤ log 512 := by
  have hl := log_le_log (by positivity) h.1
  have hu := log_le_log h.pos h.2
  rw [log_mul (by positivity) (by positivity),log_div (by norm_num) (by norm_num),log_one,
     log_rpow (by positivity)] at hl hu
  rw [abs_le]
  constructor <;> linarith only [hl,hu,log_nonneg (by norm_num : (1:ℝ) ≤ 512),
    log_nonneg (by norm_num : (1:ℝ) ≤ 3)]

theorem Power.ratio_err (h : Power K d s) (hd : 0 < d) :
    |ratio d s - eta K| ≤ log 512 / log (1+(d:ℝ)) := by
  have hp : 0 < log (1+(d:ℝ)) := log_pos (by simpa using (show 0 < (d:ℝ) by positivity))
  rw [ratio,show -log s/log (1+(d:ℝ))-eta K =
    (-log s-log (1+(d:ℝ))*eta K)/log (1+(d:ℝ)) by field_simp,abs_div,abs_of_pos hp]
  exact div_le_div_of_nonneg_right h.logarithm hp.le

theorem ratio_limit {f : ℕ → ℕ} {z κ : ℕ → ℝ}
    (hf : Tendsto f atTop atTop) (h : ∀ᶠ i in atTop, Power (κ i) (f i) (z i)) :
    Tendsto (fun i => ratio (f i) (z i) - eta (κ i)) atTop (𝓝 0) := by
  have hu : Tendsto (fun i => (f i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hf
  have hl : Tendsto (fun i => log (1+(f i:ℝ))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_atTop_mono (fun i => le_add_of_nonneg_left zero_le_one) hu)
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun i => abs_nonneg _) ?_
    ((tendsto_const_nhds (x:=log 512)).div_atTop hl)
  filter_upwards [h,hf.eventually (eventually_gt_atTop 0)] with i hi hp using hi.ratio_err hp

end SpinWave
end Plaquette
