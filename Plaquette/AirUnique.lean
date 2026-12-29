module

public import Plaquette.AirPass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Uniqueness on the real diameter and transport to the actual electronic traces. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Air
open Filter Topology Metric Coarse.Sky
variable {R r B A M L : ℝ} {F G : ℂ → ℂ} {f g : ℝ → ℂ} {x y z : ℂ}
    {u v : ℕ → ℂ → ℂ} {p q : ℕ → ℝ → ℂ}

theorem Ext.unique (hf : Ext R f F) (hg : Ext R f G) (hr : 0 < R) :
    Set.EqOn F G (disk R) := by
  refine (hf.1.analyticOnNhd Metric.isOpen_ball).eqOn_of_preconnected_of_frequently_eq
    (hg.1.analyticOnNhd Metric.isOpen_ball) (convex_ball (0:ℂ) R).isPreconnected
    (mem_ball_self hr) ?_
  have ht : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ))
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa using ht
  by_contra hn
  have he := ht.eventually (not_frequently.mp hn)
  have hp : ∀ᶠ t in 𝓝[≠] (0:ℝ), |t| < R := by
    simpa [Metric.mem_ball] using (show ∀ᶠ t in 𝓝[≠] (0:ℝ), t ∈ Metric.ball 0 R from
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 0 hr))
  obtain ⟨t,h₁,h₂⟩ := (he.and hp).exists
  exact h₁ ((hf.2 _ h₂).trans (hg.2 _ h₂).symm)

theorem Pair.actual (h : Pair R L B f g) (hr : 0 < R) (hf : Ext R f F) (hg : Ext R g G) :
    Fit R L B F G := by
  obtain ⟨X,Y,hX,hY,h⟩ := h
  intro z hz
  rw [hf.unique hX hr (mem_ball_self hr),hf.unique hX hr hz,hg.unique hY hr hz]
  exact h z hz

theorem Pair.congr (h : Pair R L B f g) {f' g' : ℝ → ℂ}
    (hf : ∀ t, |t| < R → f t = f' t) (hg : ∀ t, |t| < R → g t = g' t) :
    Pair R L B f' g' := by
  obtain ⟨F,G,hF,hG,hh⟩ := h
  exact ⟨F,G,⟨hF.1,fun t ht => (hF.2 _ ht).trans (hf _ ht)⟩,
    ⟨hG.1,fun t ht => (hG.2 _ ht).trans (hg _ ht)⟩,hh⟩


end Air
end Plaquette
