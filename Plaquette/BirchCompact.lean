module

public import Plaquette.BirchPowers
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! On a small disk the reduced heat trace is bounded independently of inverse temperature. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
open Matrix Tensor Filter Topology
open scoped ContDiff
namespace Birch
set_option synthInstance.maxSize 4096

variable {ι : Type} [Fintype ι] {B C D : Sq ι} {x : ι → ℝ} {e : ℝ}

open NormedSpace
open scoped Matrix.Norms.Operator
variable [DecidableEq ι]

open Metric

theorem all_times [Nonempty ι] {s : ℝ} (hs : 0 < s) (K : ℝ) (hk : 1 ≤ K) :
    ∃ R : ℝ, ∀ M P : CM ι, M*P = 0 → ‖M‖ ≤ K → ‖P‖ ≤ K →
      ‖exp (s • M)-P‖ ≤ 1/2 → ∀ β : ℝ, 0 ≤ β → ‖(exp (β • M)).trace‖ ≤ R := by
  have h : IsCompact ((closedBall (0:CM ι) (2*K)) ×ˢ
      (Set.Icc 0 s ×ˢ closedBall (0:CM ι) K)) :=
    (isCompact_closedBall ..).prod (isCompact_Icc.prod (isCompact_closedBall ..))
  let f (x : CM ι × ℝ × CM ι) := (x.1 * exp (x.2.1 • x.2.2)).trace
  have hc : Continuous f := (continuous_fst.mul
    (exp_continuous.comp ((continuous_fst.comp continuous_snd).smul
      (continuous_snd.comp continuous_snd)))).matrix_trace
  obtain ⟨R,hR⟩ := h.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨R,fun M P hm ha hp hu β hβ => ?_⟩
  obtain ⟨n,t,ht,rfl⟩ := split_time hs hβ
  have he : exp (((n:ℝ)*s+t) • M) = exp (s • M)^n * exp (t • M) := by
    rw [add_smul,Matrix.exp_add_of_commute _ _ (((Commute.refl M).smul_left _).smul_right _),
      mul_smul,Nat.cast_smul_eq_nsmul,Matrix.exp_nsmul]
  rw [he]
  exact hR (exp (s • M)^n,t,M)
    ⟨mem_closedBall_zero_iff.mpr (powers hm hp hk hu n),ht,mem_closedBall_zero_iff.mpr ha⟩

theorem short_disk [Nonempty ι] {M P : ℂ → CM ι}
    (hm : ContinuousAt M 0) (hp : ContinuousAt P 0) (hz : ∀ᶠ z in 𝓝 (0:ℂ), M z * P z = 0)
    (h : Tendsto (fun s : ℝ => exp (s • M 0)) atTop (𝓝 (P 0))) :
    ∃ R : ℝ, ∀ᶠ z in 𝓝 (0:ℂ), ∀ β : ℝ, 0 ≤ β → ‖(exp (β • M z)).trace‖ ≤ R := by
  obtain ⟨s,hs,hs'⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((Metric.tendsto_nhds.mp h) (1/2) (by norm_num))).exists
  let K := 1 + ‖M 0‖ + ‖P 0‖
  have hk : 1 ≤ K := by unfold K; linarith [norm_nonneg (M 0),norm_nonneg (P 0)]
  have ha : ‖M 0‖ < K := by unfold K; linarith [norm_nonneg (P 0)]
  have hb : ‖P 0‖ < K := by unfold K; linarith [norm_nonneg (M 0)]
  have hm' : ContinuousAt (fun z => s • M z) 0 :=
    (show ContinuousAt (fun _ : ℂ => s) 0 from continuousAt_const).smul hm
  have hh : Continuous (exp : CM ι → CM ι) := exp_continuous
  have hd : ContinuousAt (fun z => dist (exp (s • M z)) (P z)) 0 :=
    (hh.continuousAt.comp hm').dist hp
  obtain ⟨R,hR⟩ := all_times (ι:=ι) hs K hk
  refine ⟨R,?_⟩
  filter_upwards [hz,hm.norm.eventually (gt_mem_nhds ha),hp.norm.eventually (gt_mem_nhds hb),
    hd.eventually (gt_mem_nhds hs')] with z h₁ h₂ h₃ h₄
  change dist (exp (s • M z)) (P z) < (1/2:ℝ) at h₄
  rw [dist_eq_norm] at h₄
  exact hR (M z) (P z) h₁ (le_of_lt h₂) (le_of_lt h₃) (le_of_lt h₄)

end Birch
end Plaquette
