module

public import Plaquette.PairFilter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Absolute bounds and uniqueness of an individual Laurent coefficient without a choice of measure. -/
@[expose] public section
noncomputable section
open Finset Filter Topology
namespace Plaquette
namespace Harmonic


variable {I X : Type} [AddZeroClass X] {χ : I → X → ℂ} {a : I → ℂ} {M : ℝ}

theorem pick (h : Characters χ) (hb : Capped χ a M) (k : I)
    (hk : ∀ x, χ k x = 1) (hs : ∀ i, i ≠ k → ∃ u, χ i u = -1) : ‖a k‖ ≤ M := by
  classical
  have hl := tendsto_const_nhds (x:=M + ∑' i, ‖a i‖) |>.sub hb.1.norm.hasSum
  rw [add_sub_cancel_right] at hl
  apply ge_of_tendsto hl
  filter_upwards [eventually_ge_atTop ({k} : Finset I)] with s hsk
  obtain ⟨b,hh,h₁,h₂,h₃⟩ := kill_finite h hb k hk hs s
  have he : ∑ i ∈ s, b i = a k := by
    rw [sum_eq_single_of_mem k (singleton_subset_iff.mp hsk) h₂,h₁]
  have hz := hh.2 0
  simp only [h.start,one_mul] at hz
  have ht := hh.1.sum_add_tsum_compl (s:=s)
  rw [he] at ht
  have hw : ‖∑' i : ↥((↑s : Set I)ᶜ), b i‖ ≤ ∑' i : ↥((↑s : Set I)ᶜ), ‖a i‖ :=
    (norm_tsum_le_tsum_norm (hh.1.norm.subtype _)).trans
      ((hh.1.norm.subtype _).tsum_le_tsum (fun i => h₃ i.val) (hb.1.norm.subtype _))
  have hm := norm_sub_le (∑' i, b i) (∑' i : ↥((↑s : Set I)ᶜ), b i)
  rw [← ht,add_sub_cancel_right,ht] at hm
  change ‖a k‖ ≤ M + (∑' i, ‖a i‖) - ∑ i ∈ s, ‖a i‖
  linarith only [hm,hz,hw,hb.1.norm.sum_add_tsum_compl (s:=s)]

end Harmonic
end Plaquette
