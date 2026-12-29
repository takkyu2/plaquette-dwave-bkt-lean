module

public import Plaquette.VaneUniform
public import Plaquette.WaveCov
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Invert the discrete Gaussian variance on the compact range of observed widths. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Vane
open Filter Topology
variable {I : Set ℝ} {f : ℕ → ℝ → ℝ} {y : ℝ → ℝ} {x : ℝ} {θ : ℕ → ℝ}


open SpinWave PairLimit
theorem width {K : ℝ → ℝ} {c β : ℝ} (hc : 0 < c) (hβ : 0 < β)
    (hk : ∀ s ∈ I, K s ∈ Set.Icc c (4000*c))
    (h : ContinuousOn (fun s => variance (K s) / β) I) : ContinuousOn K I := by
  intro x hx
  by_contra hh
  obtain ⟨s,hs,hs'⟩ := not_tendsto_iff_exists_frequently_notMem.mp hh
  obtain ⟨a,ha,ha'⟩ := frequently_iff_seq_forall.mp hs'
  have hv : ∀ᶠ n in atTop, K (a n) ∈ Set.Icc c (4000*c) :=
    (tendsto_nhdsWithin_iff.mp ha).2.mono fun _ hy => hk _ hy
  obtain ⟨L,hL,φ,hφ,hf⟩ := isCompact_Icc.tendsto_subseq' hv.frequently
  have hm := ((h x hx).tendsto.comp ha).comp hφ.tendsto_atTop
  have hu := (response_limit (hc.trans_le hL.1) hf).div_const β
  have he : L = K x := response_injective (hc.trans_le hL.1) (hc.trans_le (hk _ hx).1)
    ((div_left_inj₀ hβ.ne').mp (tendsto_nhds_unique hu hm))
  rw [he] at hf
  obtain ⟨i,hi⟩ := (hf.eventually hs).exists
  exact ha' (φ i) hi

end Vane
end Plaquette
