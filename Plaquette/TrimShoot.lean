module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A closed subinterval follows both signs of a marginal coefficient. Continuity is needed only on the surviving parameters. -/
@[expose] public section
noncomputable section
open Set Filter Topology
namespace Plaquette
namespace Scale


variable {l u r : ℝ} {f : ℝ → ℝ}
theorem trim (h : l ≤ u) (hf : ContinuousOn f (Icc l u))
    (hr : 0 < r) (hl : r ≤ f l) (hu : f u ≤ -r) :
    ∃ a b, (a ≤ b ∧ Icc a b ⊆ Icc l u) ∧
      f a = r ∧ f b = -r ∧ ∀ x ∈ Icc a b, |f x| ≤ r := by
  have hp : -r ≤ r := by linarith
  have hc : ∀ {a b v : ℝ}, l ≤ a → b ≤ u → IsCompact (Icc a b ∩ f ⁻¹' {v}) := by
    intro a b v ha hb
    exact isCompact_Icc.of_isClosed_subset
      ((hf.mono (Icc_subset_Icc ha hb)).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨b,⟨⟨hb₁,hb₂⟩,hb⟩,hb'⟩ :=
    (hc (v := -r) le_rfl le_rfl).exists_isLeast
      (by obtain ⟨x,hx,he⟩ := intermediate_value_Icc' h hf (show -r ∈ Icc _ _ from ⟨hu,hp.trans hl⟩)
          exact ⟨x,hx,he⟩)
  change f b = -r at hb
  have hm := hf.mono (Icc_subset_Icc_right hb₂)
  obtain ⟨a,⟨⟨ha₁,ha₂⟩,ha⟩,ha'⟩ :=
    (hc (v := r) le_rfl hb₂).exists_isGreatest
      (by obtain ⟨x,hx,he⟩ := intermediate_value_Icc' hb₁ hm (show r ∈ Icc _ _ from ⟨hb.le.trans hp,hl⟩)
          exact ⟨x,hx,he⟩)
  change f a = r at ha
  refine ⟨a,b,⟨ha₂,Icc_subset_Icc ha₁ hb₂⟩,ha,hb,fun x hx => abs_le.mpr ⟨?_,?_⟩⟩
  · by_contra! hh
    obtain ⟨y,⟨hy,hy'⟩,he⟩ := intermediate_value_Icc' (ha₁.trans hx.1)
      (hm.mono (Icc_subset_Icc_right hx.2))
      (show -r ∈ Icc _ _ from ⟨hh.le,hp.trans hl⟩)
    have hyb := hb' (show y ∈ _ from ⟨⟨hy,hy'.trans (hx.2.trans hb₂)⟩,he⟩)
    exact hh.ne (by rwa [le_antisymm hy' (hx.2.trans hyb)] at he)
  · by_contra! hh
    obtain ⟨y,⟨hy,hy'⟩,he⟩ := intermediate_value_Icc' hx.2
      (hm.mono (Icc_subset_Icc_left (ha₁.trans hx.1)))
      (show r ∈ Icc _ _ from ⟨hb.le.trans hp,hh.le⟩)
    have hya := ha' (show y ∈ _ from ⟨⟨ha₁.trans (hx.1.trans hy),hy'⟩,he⟩)
    exact hh.ne' (by rwa [le_antisymm (hya.trans hx.1) hy] at he)

end Scale
end Plaquette
