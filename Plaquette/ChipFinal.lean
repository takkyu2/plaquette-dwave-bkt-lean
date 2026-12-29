module

public import Plaquette.ChipDiff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Terminal induction for the product of local traces. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Beads
open Filter Topology
variable {E V : Type} [DecidableEq E] [DecidableEq V]
  {A D I : Finset E} {U T : Finset V} {ends : E → Finset V}
  {F : Finset E → Finset V → ℂ} {C L c R ξ δ ε : ℝ} {k : ℕ}

variable {J : Type} [Fintype J] [DecidableEq J] {B H : ℝ} {p : ℕ}

variable {s : V → Seen J} {Y : Finset V} {f : Finset E → V → ℂ}
  {e : E}

omit [DecidableEq J] [Fintype J] in
theorem Restrained.pull (h : Restrained (insert e I) ends Y f s δ H B)
    (_he : e ∉ I) (hy : ends e ⊆ Y) (hd : ∀ g ∈ I, Disjoint (ends e) (ends g))
    (W : Finset E) (hw : W ⊆ I) (U : Finset E) (hu : U ⊆ {e}) :
    (∏ v ∈ Y, f (U ∪ W) v) =
      (∏ v ∈ Y \ ends e, f W v) * ∏ v ∈ ends e, f U v := by
  have hw' := hw.trans (subset_insert e I)
  have hu' := hu.trans (singleton_subset_iff.mpr (mem_insert_self e I))
  have hl := union_subset hu' hw'
  rw [← prod_sdiff hy]
  refine congrArg₂ (· * ·) (prod_congr rfl ?_) (prod_congr rfl ?_)
  · intro v hv
    obtain ⟨hv,hv'⟩ := mem_sdiff.mp hv
    refine h.2.2 v hv _ hl _ hw' ?_
    intro g _ hg
    have hgu : g ∉ U := fun h => hv' ((mem_singleton.mp (hu h)) ▸ hg)
    simp [hgu]
  intro v hv
  refine h.2.2 v (hy hv) _ hl _ hu' ?_
  intro g _ hg
  have hn : g ∉ W := fun h => disjoint_left.mp (hd _ (hw h)) hv hg
  simp [hn]

omit [DecidableEq J] [Fintype J] in
theorem Restrained.split (h : Restrained (insert e I) ends Y f s δ H B)
    (hy : ends e ⊆ Y) (he : e ∉ I) (hd : ∀ g ∈ I, Disjoint (ends e) (ends g)) :
    mob (fun U => ∏ v ∈ Y, f U v) (insert e I) =
      mob (fun U => ∏ v ∈ Y \ ends e, f U v) I *
      ((∏ v ∈ ends e, f {e} v) - (∏ v ∈ ends e, f ∅ v)) := by
  rw [mob_insert _ he,mul_sub,← mob_mul,← mob_mul]
  refine congrArg₂ (· - ·) (mob_congr fun W hw => ?_) (mob_congr fun W hw => ?_)
  · simpa only [singleton_union] using h.pull he hy hd W hw {e} le_rfl
  simpa only [empty_union] using h.pull he hy hd W hw ∅ (empty_subset _)

omit [DecidableEq J] in
theorem Restrained.collect (h : Restrained I ends Y f s δ H B)
    (hR : Rates J p δ H) (hb : 0 ≤ B) (hy : ∀ e ∈ I, ends e ⊆ Y)
    (hc : ∀ e ∈ I, (ends e).card = 2)
    (hd : ∀ e ∈ I, ∀ g ∈ I, e ≠ g → Disjoint (ends e) (ends g)) :
    ‖mob (fun U => ∏ v ∈ Y, f U v) I‖ ≤ chips I ends δ H s * (2*B)^Y.card := by
  induction I using Finset.induction_on generalizing Y with
  | empty =>
    rw [mob_empty,chips,prod_empty,one_mul,norm_prod]
    rw [← prod_const]
    gcongr with v hv
    exact (h.1 v hv _ le_rfl).trans (by linarith)
  | @insert e I he ih =>
    have hi := subset_insert e I
    have h₀ := mem_insert_self e I
    have hf := hy e h₀
    have hh (g) (hg : g ∈ I) := hd e h₀ g (hi hg) (fun h => he (h.symm ▸ hg))
    have hy' (g) (hg : g ∈ I) : ends g ⊆ Y \ ends e :=
      fun _ hv => mem_sdiff.mpr ⟨hy _ (hi hg) hv,disjoint_left.mp (hh g hg).symm hv⟩
    have hl := hR.chips_nn I ends s
    have ht := ih (h.shrink hi sdiff_subset) hy' (fun _ hg => hc _ (hi hg))
      (fun _ hg _ hj => hd _ (hi hg) _ (hi hj))
    rw [h.split hf he hh,norm_mul,chips,prod_insert he]
    refine (mul_le_mul ht (h.pair hR hb h₀ (hc e h₀) hf) (norm_nonneg _) (by positivity)).trans_eq ?_
    have hg := card_sdiff_add_card_eq_card hf
    rw [hc e h₀] at hg
    unfold chips
    rw [← hg,pow_add]
    ring

end Beads
end Plaquette
