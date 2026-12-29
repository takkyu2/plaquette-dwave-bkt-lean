module

public import Plaquette.SwellBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Continuity of the exact discrete Gaussian winding variance at every positive width. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace SpinWave
open Filter Topology PairLimit Height
set_option synthInstance.maxSize 4096


variable {K L : ℝ}

theorem single_mono (hK : 0 < K) (h : K ≤ L) (j : ℤ) : single K j ≤ single L j := by
  rw [single,single,Real.exp_le_exp,neg_div,neg_div,neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (mul_le_mul_of_nonneg_left h (by norm_num))

theorem single_limit {α : Type} {l : Filter α} {f : α → ℝ} (hK : 0 < K)
    (hf : Tendsto f l (𝓝 K)) (j : ℤ) :
    Tendsto (fun i => single (f i) j) l (𝓝 (single K j)) := by
  unfold single
  exact (tendsto_const_nhds.div (tendsto_const_nhds.mul hf) (by positivity)).rexp

theorem response_limit {α : Type} {l : Filter α} {f : α → ℝ} (hK : 0 < K)
    (hf : Tendsto f l (𝓝 K)) :
    Tendsto (fun i => variance (f i)) l (𝓝 (variance K)) := by
  have hh : ∀ᶠ i in l, 0 < f i ∧ f i < 2*K := hf.eventually (Ioo_mem_nhds hK (by linarith : K < 2*K))
  unfold variance theta
  apply Tendsto.div _ _ (theta_pos hK).ne'
  · refine tendsto_tsum_of_dominated_convergence (weighted_sum (K:=2*K) (by positivity))
      (fun j => tendsto_const_nhds.mul (single_limit hK hf j)) ?_
    filter_upwards [hh] with i hi j
    have hp := single_pos (f i) j
    rw [Real.norm_eq_abs,weighted,abs_of_nonneg (mul_nonneg (sq_nonneg _) hp.le)]
    exact mul_le_mul_of_nonneg_left (single_mono hi.1 hi.2.le j) (sq_nonneg _)
  refine tendsto_tsum_of_dominated_convergence (single_sum (K:=2*K) (by positivity))
    (single_limit hK hf) ?_
  filter_upwards [hh] with i hi j
  rw [Real.norm_eq_abs,abs_of_pos (single_pos _ _)]
  exact single_mono hi.1 hi.2.le j

end SpinWave
end Plaquette
