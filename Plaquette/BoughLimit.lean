module

public import Plaquette.BoughTube
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Convergence on a fixed field and along sequences approaching it. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Bough
open Filter Topology Metric Coarse.Sky Arbor
open scoped Classical
variable {n m k d : ℕ} {a b t R V M L q x y z : ℝ} {f g : ℝ → ℝ} {F G : ℂ → ℂ}

open Seed.Coat Coarse.Choices Veil Harmonic
variable {α : Type} {I : α → Prop} {P : ∀ n, α → ℝ → Errors n} {u : ℕ → α → ℝ}

theorem derivative_limit (ha : Big a) (hr : 0 < R) (hp : Patches I P)
    (ht : ∀ᶠ n in atTop, ∀ s, I s → Tube a R (P n s)) :
    Uniform I (slope a P) := by
  have he : 0 < early a := zpow_pos ha.pos _
  have hf := (Track.Rain.stage ha).and ht
  refine uniform_slope ha (mul_pos hr he) (show (0:ℝ) ≤ 10 by norm_num) hp ?_ ?_
  · filter_upwards [hf] with n hn s hs t h
    have hu := hn.2 s hs
    exact hu.cost (h.trans_le (hu.real hn.1).1)
  filter_upwards [hf] with n hn s hs using ((hn.2 s hs).sample ha hr hn.1).2

theorem Uniform.follows (h : Uniform I u) {s : α}
    {w : ℕ → α} (hw : ∀ᶠ n in atTop, I (w n))
    (hc : ∀ᶠ n in atTop, Tendsto (fun m => u n (w m)) atTop (𝓝 (u n s)))
    (hx : Tendsto (fun n => u n s) atTop (𝓝 x)) :
    Tendsto (fun n => u n (w n)) atTop (𝓝 x) := by
  rw [Metric.tendsto_nhds] at hx ⊢
  intro ε hε
  have hp : 0 < ε/3 := by positivity
  obtain ⟨n,⟨hn,hg⟩,hsmall⟩ := (((h _ hp).and hc).and (hx _ hp)).exists
  filter_upwards [hw,eventually_ge_atTop n,Metric.tendsto_nhds.mp hg _ hp] with m hm he hnear
  have hd : dist (u m (w m)) (u n (w m)) < ε/3 := by
    rw [dist_comm,Real.dist_eq]
    exact hn m he _ hm
  calc
    _ ≤ dist (u m (w m)) (u n (w m)) + dist (u n (w m)) x := dist_triangle ..
    _ < ε := by linarith [dist_triangle (u n (w m)) (u n s) x]

end Bough
end Plaquette
