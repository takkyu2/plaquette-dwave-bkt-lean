module

public import Plaquette.ToneCot
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

/-! All finite torus diagonal resistances with their explicit infinite-volume limits. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Height
namespace Diagonal
open Matrix Real Filter Topology
open scoped ComplexConjugate
set_option synthInstance.maxSize 4096
variable {n : ℕ}


def odd (k : ℕ) := 2/(2*(k:ℝ)+1)
def series (r : ℕ) := ∑ k ∈ range r, odd k

theorem step_err {k : ℕ} (hk : 2*(k+1) ≤ side n) :
    |diag n (k+1) - diag n k - odd k/π| ≤ 9 / side n := by
  have hl := Lpos n
  have hs := sin_pos_of_pos_of_lt_pi (pitch_low n k)
    (show pitch n k < π by linarith [pitch_high hk,pi_pos])
  have hu := cot_diff (pitch_low n k) (pitch_high hk)
  rw [← sin_sum n k,mul_div_cancel_right₀ _ hs.ne'] at hu
  refine (abs_sub_le _ ((∑ r : Coord n, tone k r)/side n) _).trans ?_
  have hc : |((∑ r : Coord n, tone k r) - 1/pitch n k)/side n| ≤ 1/side n := by
    rw [abs_div,abs_of_pos hl]
    exact div_le_div_of_nonneg_right hu hl.le
  rw [sub_div,show 1/pitch n k/side n = odd k/π by
    unfold pitch odd
    field_simp] at hc
  exact (add_le_add (diag_sine n k) hc).trans_eq (by ring)

theorem diag_err {r : ℕ} (hr : 2*r ≤ side n) :
    |diag n r - series r/π| ≤ r*(9 / side n) := by
  have h := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s:=range r) (fun k hk =>
    step_err (n:=n) (k:=k) (by have := mem_range.mp hk;omega)))
  rw [sum_sub_distrib,sum_range_sub,← Finset.sum_div,sum_const,card_range,nsmul_eq_mul] at h
  have he : diag n 0 = 0 := by simp [diag,resistance_eq]; exact sub_self _
  rwa [he,sub_zero] at h

theorem series_low (r : ℕ) : log (1+(r:ℝ)) ≤ series r := by
  simpa only [series,odd,div_eq_mul_inv,harmonicSum,Finset.mul_sum] using harmonic_log r

theorem odd_high (k : ℕ) :
    odd k ≤ log (1+((k:ℝ)+1)) - log (1+k) + 3/(1+k) - 3/(1+(k+1)) := by
  have h := log_le_sub_one_of_pos (show 0 < (1+(k:ℝ))/(1+(k+1)) by positivity)
  rw [log_div (by positivity) (by positivity)] at h
  refine le_trans (b:=1-(1+(k:ℝ))/(1+(k+1))+3/(1+k)-3/(1+(k+1))) ?_ (by linarith)
  rw [odd]
  field_simp
  linarith

theorem series_high (r : ℕ) : series r ≤ log (1+(r:ℝ)) + 3 - 3/(1+r) := by
  induction r with
  | zero => norm_num [series]
  | succ r ih =>
    rw [series,sum_range_succ,Nat.cast_succ]
    change series r + _ ≤ _
    linarith only [odd_high r,ih]

theorem diag_log {r : ℕ} (hr : 2*r ≤ side n) :
    |diag n r - log (1+(r:ℝ))/π| ≤ 6 := by
  refine (abs_sub_le _ (series r/π) _).trans ?_
  rw [← sub_div,abs_div,abs_of_pos pi_pos,abs_of_nonneg (sub_nonneg.mpr (series_low r))]
  have h : r*(9 / (side n:ℝ)) ≤ 5 := by
    have hp := Lpos n
    have ht : (2:ℝ)*r ≤ side n := by exact_mod_cast hr
    field_simp
    linarith
  have ht : (series r - log (1+(r:ℝ)))/π ≤ 1 := by
    apply (div_le_iff₀ pi_pos).mpr
    linarith only [Real.pi_gt_three,series_high r,show 0 ≤ 3/(1+(r:ℝ)) by positivity]
  linarith only [diag_err hr,h,ht]

end Diagonal
end Height
end Plaquette
