module

public import Plaquette.BoughLimit
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A local uniform Cauchy criterion for differentiability of the thermodynamic pressure. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Bough
open Filter Topology Metric
variable {U : Set ℝ} {v : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {x : ℝ}

theorem Uniform.uniformly (hu : Uniform (· ∈ U) v) :
    ∃ G, TendstoUniformlyOn v G atTop U := by
  have hx : ∀ x, ∃ z, x ∈ U → Tendsto (fun n => v n x) atTop (𝓝 z) := by
    intro x
    by_cases h : x ∈ U
    · obtain ⟨z,hz⟩ := hu.exists_limit (s:=x) h
      exact ⟨z,fun _ => hz⟩
    exact ⟨0,fun he => (h he).elim⟩
  choose G hG using hx
  refine ⟨G,tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  filter_upwards [hu _ (half_pos hε)] with n hn x hs
  rw [dist_comm,Real.dist_eq]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  apply le_of_tendsto ((tendsto_const_nhds (x:=v n x)).sub (hG x hs)).abs
  filter_upwards [eventually_ge_atTop n] with m hm using (hn m hm x hs).le

theorem Uniform.smooth (hu : Uniform (· ∈ U) (fun n => deriv (v n))) (ho : IsOpen U)
    (hd : ∀ᶠ n in atTop, ∀ x ∈ U, ContDiffAt ℝ 1 (v n) x)
    (hg : ∀ x ∈ U, Tendsto (fun n => v n x) atTop (𝓝 (g x))) (hx : x ∈ U) :
    DifferentiableAt ℝ g x ∧ ContinuousAt (deriv g) x := by
  obtain ⟨G,hG⟩ := hu.uniformly
  have hh : ∀ x ∈ U, HasDerivAt g (G x) x := by
    intro z hz
    refine hasDerivAt_of_tendstoUniformlyOn ho hG ?_ hg hz
    filter_upwards [hd] with n hn y hy
    exact ((hn y hy).differentiableAt one_ne_zero).hasDerivAt
  have hc : ContinuousOn G U := by
    refine hG.continuousOn (Eventually.frequently ?_)
    filter_upwards [hd] with n hn y hy
    exact ((hn y hy).derivWithin (m:=0) (by simp)).continuousAt.continuousWithinAt
  refine ⟨(hh x hx).differentiableAt,(hc.continuousAt (ho.mem_nhds hx)).congr ?_⟩
  filter_upwards [ho.mem_nhds hx] with y hy using (hh y hy).deriv.symm

end Bough
end Plaquette
