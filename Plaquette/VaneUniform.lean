module

public import Plaquette.Vane
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Uniformity of the moving-field limit on any compact set. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Vane
open Filter Topology
variable {I : Set ℝ} {f : ℕ → ℝ → ℝ} {y : ℝ → ℝ} {x : ℝ} {θ : ℕ → ℝ}


theorem Follows.uniform (h : Follows f y I) (hc : IsCompact I) :
    TendstoUniformlyOn f y atTop I := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε he => ?_
  by_contra hh
  have hb : ∃ᶠ n in atTop, ∃ x ∈ I, ε ≤ dist (y x) (f n x) := by
    refine frequently_atTop.mpr fun N => ?_
    by_contra! hm
    exact hh (eventually_atTop.mpr ⟨N,hm⟩)
  obtain ⟨φ,hφ,ha⟩ := extraction_of_frequently_atTop hb
  choose a ha' ha using ha
  obtain ⟨x,hx,ψ,hψ,ht⟩ := hc.tendsto_subseq ha'
  have hv : Tendsto (fun n => y ((a ∘ ψ) n)) atTop (𝓝 (y x)) :=
    (h.continuous x hx).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall fun n => ha' _⟩)
  have hu := h.along hx ht (hφ.comp hψ)
  have hm := hv.dist hu
  rw [dist_self] at hm
  obtain ⟨i,hi⟩ := (hm.eventually (gt_mem_nhds he)).exists
  exact (ha (ψ i)).not_gt hi

end Vane
end Plaquette
