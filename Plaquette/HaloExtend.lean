module

public import Plaquette.VaneUniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Restrict a sequential compactness argument to fields in a closed interval. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Result
open Filter Topology
set_option synthInstance.maxSize 4096

variable {i j : ℝ} {A : ℝ → ℝ} {f : ℕ → ℝ → ℝ}

theorem closed_uniform
    (h : ∀ s ∈ Set.Icc i j, ∀ u : ℕ → ℝ, (∀ d, u d ∈ Set.Icc i j) →
      Tendsto u atTop (𝓝 s) → Tendsto (fun n => f n (u n)) atTop (𝓝 (A s))) :
    ContinuousOn A (Set.Icc i j) ∧ TendstoUniformlyOn f A atTop (Set.Icc i j) := by
  let p (x : ℝ) := min j (max i x)
  have he (s : ℝ) (hs : s ∈ Set.Icc i j) : p s = s := by
    unfold p
    rw [max_eq_right hs.1,min_eq_right hs.2]
  have hf : Vane.Follows (fun n s => f n (p s)) A (Set.Icc i j) := by
    intro s hs θ hθ
    have ht : Continuous p := continuous_const.min (continuous_const.max continuous_id)
    apply h s hs (p ∘ θ)
    · exact fun d => ⟨le_min (hs.1.trans hs.2) (le_max_left ..), min_le_left ..⟩
    · rw [← he s hs]
      exact (ht.tendsto s).comp hθ
  refine ⟨hf.continuous,Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hf.uniform isCompact_Icc) ε hε] with n hn s hs
  simpa only [he _ hs] using hn s hs

end Result
end Plaquette
