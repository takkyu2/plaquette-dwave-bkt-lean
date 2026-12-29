module

public import Plaquette.WaveVar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! The variance strictly identifies the spin-wave parameter, including the winding correction. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace SpinWave
open Filter Topology PairLimit Height
set_option synthInstance.maxSize 4096


variable {K L : ℝ}

def wedge (K L : ℝ) (i j : ℤ) :=
  ((j:ℝ)^2 - (i:ℝ)^2) * (single L j * single K i - single K j * single L i)

theorem wedge_pos (hK : 0 < K) (hL : K < L) {i j : ℤ} (h : (i:ℝ)^2 < (j:ℝ)^2) :
    0 < wedge K L i j := by
  have hp := hK.trans hL
  refine mul_pos (sub_pos.mpr h) (sub_pos.mpr ?_)
  simp only [single,← Real.exp_add,Real.exp_lt_exp]
  field_simp
  linarith only [mul_pos (sub_pos.mpr h) (sub_pos.mpr hL)]

theorem wedge_nonneg (hK : 0 < K) (hL : K < L) (i j : ℤ) : 0 ≤ wedge K L i j := by
  rcases lt_trichotomy ((i:ℝ)^2) ((j:ℝ)^2) with h|h|h
  · exact (wedge_pos hK hL h).le
  · simp [wedge,h]
  rw [show wedge K L i j = wedge K L j i by unfold wedge;ring]
  exact (wedge_pos hK hL h).le

def total (K : ℝ) := ∑' j, weighted K j

def row (K L : ℝ) (i : ℤ) :=
  total L * single K i - total K * single L i - theta L * weighted K i +
    theta K * weighted L i

theorem row_sum (hK : 0 < K) (hL : 0 < L) (i : ℤ) :
    HasSum (wedge K L i) (row K L i) := by
  have h := ((((weighted_sum hL).hasSum.mul_right (single K i)).sub
    ((weighted_sum hK).hasSum.mul_right (single L i))).sub
    ((single_sum hL).hasSum.mul_right (weighted K i))).add
      ((single_sum hK).hasSum.mul_right (weighted L i))
  convert h using 1
  ext j
  unfold wedge weighted
  ring
  rfl

theorem strict_response (hK : 0 < K) (hL : K < L) : variance K < variance L := by
  have hp := hK.trans hL
  have hv (i : ℤ) : 0 ≤ row K L i := by
    rw [← (row_sum hK hp i).tsum_eq]
    exact tsum_nonneg (wedge_nonneg hK hL i)
  have hw : 0 < row K L 0 := by
    rw [← (row_sum hK hp 0).tsum_eq]
    exact lt_of_lt_of_le (wedge_pos hK hL (i:=0) (j:=1) (by norm_num))
      ((row_sum hK hp 0).summable.le_tsum 1 (fun j _ => wedge_nonneg hK hL 0 j))
  have hs : HasSum (row K L)
      (total L * theta K - total K * theta L - theta L * total K + theta K * total L) :=
    ((((single_sum hK).hasSum.mul_left (total L)).sub
      ((single_sum hp).hasSum.mul_left (total K))).sub
      ((weighted_sum hK).hasSum.mul_left (theta L))).add
        ((weighted_sum hp).hasSum.mul_left (theta K))
  have ht := hw.trans_le (hs.summable.le_tsum 0 (fun i _ => hv i))
  rw [hs.tsum_eq] at ht
  rw [variance,variance,div_lt_div_iff₀ (theta_pos hK) (theta_pos hp)]
  change total K * theta L < total L * theta K
  linarith only [ht]

theorem response_injective (hK : 0 < K) (hL : 0 < L)
    (he : variance K = variance L) : K = L := by
  rcases lt_trichotomy K L with h|h|h
  · exact False.elim ((strict_response hK h).ne he)
  · exact h
  exact False.elim ((strict_response hL h).ne he.symm)

end SpinWave
end Plaquette
