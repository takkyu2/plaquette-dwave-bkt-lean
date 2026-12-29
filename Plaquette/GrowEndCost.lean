module

public import Plaquette.GrowCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! At the common stopping depth even the closed-sector relative error tends to zero. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Horizon
open Filter Topology Harmonic Test Height Coarse Coarse.Background
variable {n d m k : ℕ} {u w : Winding} {U V ε a z : ℝ}

open Scale
def error (d : ℕ) (U V : ℝ) (m : ℕ) :=
  (rim (m+1) * lengthR d)^2 * width (U+V) m

theorem error_zero (d : ℕ) (U V : ℝ) : Tendsto (error d U V) atTop (𝓝 0) := by
  have h := (tendsto_pow_const_mul_const_pow_of_lt_one 4 (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) < 1)).comp (tendsto_add_atTop_nat 2)
  let A := (40000 * lengthR d)^2 * (U+V) * 4
  have hh := h.const_mul A
  rw [mul_zero] at hh
  refine hh.congr ?_
  intro m
  simp only [Function.comp_apply]
  rw [error,rim,radius,width,pow_add]
  unfold A
  push_cast
  ring

theorem price (h : (side n:ℝ) < boundary d (m+1)) (hU : 0 ≤ U) (hV : U ≤ V) :
    ends n (levels d m) m U ((rim (m+1)*lengthR d)^2*width V m) := by
  rw [boundary,length_next,← mul_assoc] at h
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h.le 2)
    (show 0 ≤ width U m by unfold width;positivity)).trans ?_
  rw [mul_pow,mul_comm _ (lengthR (levels d m)^2),mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hV (by positivity)) (sq_nonneg _)) (sq_nonneg _)

theorem fits (hd : 4003 ≤ lengthR d) (hU : 0 ≤ U) (hV : 0 ≤ V) :
    ∀ᶠ n : ℕ in atTop, Calibrated n d (depth hd n) 0 U V (error d U V (depth hd n)) ∧
      error d U V (depth hd n) ≤ 1/100 := by
  have he := (error_zero d U V).comp (deep hd)
  filter_upwards [reach d 1, he.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/100))] with n hn he'
  obtain ⟨ha,hb,hc⟩ := active hd hn
  have hh := hb.short (u:=0) (by simpa [size] using zero_le_one.trans (radius_one (depth hd n)))
  exact ⟨⟨ha,hh.1,hh.2,price hc hU (le_add_of_nonneg_right hV),
    price hc hV (le_add_of_nonneg_left hU)⟩,he'.le⟩

end Horizon
end Plaquette
