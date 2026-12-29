module

public import Plaquette.WaveFit
public import Plaquette.WaveCov
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Subsequence uniqueness from one local kernel, or one measured stiffness. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace SpinWave
open Filter Topology PairLimit Height
set_option synthInstance.maxSize 4096


theorem pin {f : ℕ → ℝ} {P : ℝ → Prop} {c : ℝ}
    (h : ∀ᶠ i in atTop, f i ∈ Set.Icc c (4000*c))
    (hm : ∀ K, c ≤ K → K ≤ 4000*c → ∀ ψ : ℕ → ℕ,
      StrictMono ψ → Tendsto (f ∘ ψ) atTop (𝓝 K) → P K)
    (hu : ∀ K L, c ≤ K → c ≤ L → P K → P L → K = L) :
    ∃ K, c ≤ K ∧ K ≤ 4000*c ∧ P K ∧ Tendsto f atTop (𝓝 K) := by
  obtain ⟨K,⟨hk,hk'⟩,ψ,hψ,ht⟩ := isCompact_Icc.tendsto_subseq' h.frequently
  have he := hm K hk hk' ψ hψ ht
  refine ⟨K,hk,hk',he,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  by_contra hh
  have hb : ∃ᶠ i in atTop, ε ≤ dist (f i) K := by
    simpa only [not_lt] using (show ∃ᶠ i in atTop, ¬ dist (f i) K < ε from
      not_eventually.mp hh)
  have hc : IsCompact (Set.Icc c (4000*c) ∩ {x : ℝ | ε ≤ dist x K}) :=
    isCompact_Icc.inter_right (isClosed_le continuous_const (continuous_id.dist continuous_const))
  have hd : ∃ᶠ i in atTop, f i ∈ Set.Icc c (4000*c) ∩ {x : ℝ | ε ≤ dist x K} :=
    (hb.and_eventually h).mono (fun _ hi => ⟨hi.2,hi.1⟩)
  obtain ⟨L,⟨⟨hl,hl'⟩,hh'⟩,τ,hτ,hu'⟩ := hc.tendsto_subseq' hd
  have hlk := hu L K hl hk (hm L hl hl' τ hτ hu') he
  exact hε.not_ge (by simpa [hlk] using (show ε ≤ dist L K from hh'))

variable {X : Type} {V : Boxes X} {F : ℕ → Bool → ℝ} {β c : ℝ} {κ : ℕ → ℝ}
  {K : ℝ}

theorem Coupled.response (h : Coupled κ V F β c) (hβ : 0 < β)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) (hk : 0 < K)
    (ht : Tendsto (κ ∘ ψ) atTop (𝓝 K)) (b : Bool) :
    Tendsto (fun i => F (ψ i) b) atTop (𝓝 (variance K / β)) := by
  have hv := (((h.2.1 b).comp hψ.tendsto_atTop).add (response_limit hk ht)).div_const β
  simpa only [Function.comp_def,sub_add_cancel,zero_add,mul_div_cancel_left₀ _ hβ.ne'] using hv

theorem Coupled.identify (h : Coupled κ V F β c) (hβ : 0 < β) (hc : 0 < c)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) (hk : c ≤ K) (hk' : K ≤ 4000*c)
    (ht : Tendsto (κ ∘ ψ) atTop (𝓝 K)) :
    Identified ψ κ F β c K :=
  ⟨hk,hk',eta_pos (hc.trans_le hk),div_pos (variance_pos (hc.trans_le hk)) hβ,
    ht,h.response hβ hψ (hc.trans_le hk) ht⟩

end SpinWave
end Plaquette
