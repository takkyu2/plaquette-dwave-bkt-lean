module

public import Plaquette.HaloResult
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! The field that realizes a density is continuous up to the two end densities. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Result
open Filter Topology
set_option synthInstance.maxSize 4096

variable {ρ q : ℝ → ℝ} {S B : Set ℝ}

theorem inverse_field (hS : IsCompact S) (hc : ContinuousOn ρ S)
    (he : ∀ b ∈ B, ∃! s, s ∈ S ∧ ρ s = b) :
    ∃ q : ℝ → ℝ, ContinuousOn q B ∧ ∀ b ∈ B, q b ∈ S ∧ ρ (q b) = b := by
  choose! q hq using fun b hb => (he b hb).exists
  refine ⟨q,?_,hq⟩
  intro b hb
  by_contra hh
  obtain ⟨T,hT,hh'⟩ := not_tendsto_iff_exists_frequently_notMem.mp hh
  obtain ⟨a,ha,ha'⟩ := frequently_iff_seq_forall.mp
    (hh'.and_eventually (show ∀ᶠ x in 𝓝[B] b, x ∈ B from self_mem_nhdsWithin))
  have hm (n) := hq _ (ha' n).2
  obtain ⟨s,hs,φ,hφ,ht⟩ := hS.tendsto_subseq (x:=q ∘ a) (fun n => (hm n).1)
  have hv := (hc s hs).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall fun n => (hm (φ n)).1⟩)
  have hu : Tendsto (a ∘ φ) atTop (𝓝 (ρ s)) := hv.congr fun n => (hm (φ n)).2
  have hρ := tendsto_nhds_unique hu ((tendsto_nhdsWithin_iff.mp ha).1.comp hφ.tendsto_atTop)
  have hid := (he b hb).unique ⟨hs,hρ⟩ (hq _ hb)
  rw [hid] at ht
  obtain ⟨n,hn⟩ := (ht.eventually hT).exists
  exact (ha' (φ n)).1 hn

end Result
end Plaquette
