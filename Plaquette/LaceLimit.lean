module

public import Plaquette.LacePhysical
public import Plaquette.LacePos
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Uniform convergence of all characters follows from summability of the one-axis weights. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace SpinWave
open Filter Topology PairLimit Height
set_option synthInstance.maxSize 4096

open Harmonic Flux
variable {K L β r s t u ε a : ℝ}

open Horizon
variable {n : ℕ} {f : Winding → ℝ}
  {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]
  {G : Cell P I E} {k : Option ℕ}

def lawWeight (K : ℝ) (j : ℤ) := single K j / theta K
def distance (K L : ℝ) := ∑' j, |lawWeight L j - lawWeight K j|

theorem law_sum (hK : 0 < K) : Summable (lawWeight K) := (single_sum hK).div_const _

theorem law_distance {f : ℕ → ℝ} (hK : 0 < K) (hf : Tendsto f atTop (𝓝 K)) :
    Tendsto (fun n => distance K (f n)) atTop (𝓝 0) := by
  have hh : ∀ᶠ n in atTop, 0 < f n ∧ f n < 2*K :=
    hf.eventually (Ioo_mem_nhds hK (by linarith : K < 2*K))
  have ht : Tendsto (fun n => theta (f n)) atTop (𝓝 (theta K)) := by
    refine tendsto_tsum_of_dominated_convergence (single_sum (K:=2*K) (by positivity))
      (single_limit hK hf) ?_
    filter_upwards [hh] with n hn j
    rw [Real.norm_eq_abs,abs_of_pos (single_pos _ _)]
    exact single_mono hn.1 hn.2.le j
  have hz (j : ℤ) : Tendsto (fun n => |lawWeight (f n) j - lawWeight K j|)
      atTop (𝓝 (0:ℝ)) := by
    simpa [lawWeight] using (((single_limit hK hf j).div ht (theta_pos hK).ne').sub_const
      (lawWeight K j)).abs
  have h := (single_sum (K:=2*K) (by positivity)).add (law_sum hK)
  suffices Tendsto (fun n => distance K (f n)) atTop (𝓝 (∑' _j : ℤ, (0:ℝ))) by
    simpa using this
  refine tendsto_tsum_of_dominated_convergence h hz ?_
  filter_upwards [hh] with n hn j
  simp only [Real.norm_eq_abs,abs_abs]
  have hp (x : ℝ) (hx : 0 < x) : 0 ≤ lawWeight x j :=
    (div_pos (single_pos _ _) (theta_pos hx)).le
  refine (abs_sub ..).trans ?_
  rw [abs_of_nonneg (hp _ hn.1),abs_of_nonneg (hp _ hK)]
  exact add_le_add_left ((div_le_self (single_pos _ _).le
    (theta_least hn.1)).trans (single_mono hn.1 hn.2.le j)) _

theorem curve_sum (hK : 0 < K) (t : ℝ) :
    HasSum (fun j : ℤ => Real.cos ((j:ℝ)*t) * lawWeight K j) (curve K t) :=
  ((angular_sum hK t).hasSum.div_const _).congr_fun (fun _ => (mul_div_assoc ..).symm)

theorem curve_dist (hK : 0 < K) (hL : 0 < L) (t : ℝ) :
    |curve L t - curve K t| ≤ distance K L := by
  have hd := ((law_sum hL).sub (law_sum hK)).abs
  have hh := (curve_sum hL t).sub (curve_sum hK t)
  refine abs_le.mpr ⟨neg_le.mp (hasSum_le (fun j =>
    (neg_le_abs _).trans ?_) hh.neg hd.hasSum),hasSum_le (fun j =>
    (le_abs_self _).trans ?_) hh hd.hasSum⟩
  all_goals
    simp only [← mul_sub,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)

theorem log_lip (ha : 0 < a) (hr : a ≤ r) (hs : a ≤ s) :
    |Real.log r - Real.log s| * a ≤ |r-s| := by
  have hu (x y : ℝ) (hx : a ≤ x) (hy : a ≤ y) :
      (Real.log x - Real.log y) * a ≤ |x-y| := by
    have hp := ha.trans_le hx
    have hq := ha.trans_le hy
    rw [← Real.log_div hp.ne' hq.ne']
    by_cases hl : 0 ≤ Real.log (x/y)
    · refine (mul_le_mul_of_nonneg_left hy hl).trans ?_
      refine (mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos (div_pos hp hq)) hq.le).trans ?_
      rw [sub_mul,div_mul_cancel₀ _ hq.ne',one_mul]
      exact le_abs_self _
    exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hl) ha.le).trans (abs_nonneg _)
  rw [← abs_of_pos ha,← abs_mul,abs_le]
  exact ⟨neg_le.mp (by rw [← neg_mul,neg_sub,abs_sub_comm];exact hu _ _ hs hr),hu _ _ hr hs⟩

end SpinWave
end Plaquette
