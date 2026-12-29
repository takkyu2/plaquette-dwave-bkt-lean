module

public import Plaquette.WavePick
public import Plaquette.WavePower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Agreement of the asymptotic exponent and the equilibrium twist on every local subsequence. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace SpinWave
open Filter Topology PairLimit Height
set_option synthInstance.maxSize 4096


variable {X : Type} {V : Boxes X} {F : ℕ → Bool → ℝ} {β c : ℝ} {κ : ℕ → ℝ}

theorem Coupled.law [Nonempty X] [Countable X] (h : Coupled κ V F β c)
    (hc : 0 < c) (hβ : 0 < β) : Law V F β c := by
  have hr : ∀ᶠ i in atTop, κ i ∈ Set.Icc c (4000*c) :=
    h.1.mono fun _ hi => ⟨hi.1,hi.2.1⟩
  have hp : ∀ᶠ i in atTop, Bounds V i (κ i) := h.1.mono fun _ hi => hi.2.2
  refine ⟨κ,h,fun ψ hψ => compact ψ hψ ?_,?_,?_⟩
  · exact h.1.mono fun n hn x y hxy a => (hn.2.2 x y hxy a).bound (hc.trans_le hn.1)
  · intro ψ G hψ hG
    have hh : ∀ K, c ≤ K → K ≤ 4000*c → ∀ ρ : ℕ → ℕ, StrictMono ρ →
        Tendsto ((κ ∘ ψ) ∘ ρ) atTop (𝓝 K) → Decay G K :=
      fun K hK _ ρ hρ hκ => (hG.sub hρ).decay (hψ.comp hρ) hp (hc.trans_le hK) hκ
    obtain ⟨K,hl,hu,hd,ht⟩ := pin (f:=κ ∘ ψ) (P:=Decay G) (hψ.tendsto_atTop.eventually hr) hh
      (fun _ _ hk hl => unique_decay (hc.trans_le hk) (hc.trans_le hl))
    exact ⟨K,h.identify hβ hc hψ hl hu ht,hd⟩

  intro ψ b t hψ hT
  have hu (K L : ℝ) (hk : 0 < K) (hl : 0 < L) (he : t = variance K / β)
      (hf : t = variance L / β) : K = L := by
    apply response_injective hk hl
    have H := congrArg (fun z => z * β) (he.symm.trans hf)
    simpa only [div_mul_cancel₀ _ hβ.ne'] using H
  have hh : ∀ K, c ≤ K → K ≤ 4000*c → ∀ ρ : ℕ → ℕ, StrictMono ρ →
      Tendsto ((κ ∘ ψ) ∘ ρ) atTop (𝓝 K) → t = variance K / β :=
    fun K hK _ ρ hρ hκ => tendsto_nhds_unique (hT.comp hρ.tendsto_atTop)
      (h.response hβ (hψ.comp hρ) (hc.trans_le hK) hκ b)
  obtain ⟨K,hl,hh',hd,ht⟩ := pin (f:=κ ∘ ψ) (P:=fun K => t = variance K / β)
    (hψ.tendsto_atTop.eventually hr) hh
    (fun K L hk hl => hu K L (hc.trans_le hk) (hc.trans_le hl))
  exact ⟨K,h.identify hβ hc hψ hl hh' ht,hd,fun L hp he => hu L K hp (hc.trans_le hl) he hd⟩

theorem law_of [Nonempty X] [Countable X] (hc : 1344000 ≤ c) (hβ : 0 < β)
    (h : ∀ t, 0 < t → t ≤ 1/100000 → ∀ᶠ n in atTop, ∃ K, Fit V F β c t n K) :
    Law V F β c := by
  obtain ⟨κ,hh⟩ := fitting hc h
  exact hh.law (by linarith) hβ

end SpinWave
end Plaquette
