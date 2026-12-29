module

public import Plaquette.AirUltra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The Schwarz estimate upgrades convergence to locally uniform convergence without shrinking the disk. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Air
open Filter Topology Metric Coarse.Sky
variable {R r B A M L : ℝ} {F G : ℂ → ℂ} {f g : ℝ → ℂ} {x y z : ℂ}
    {u v : ℕ → ℂ → ℂ} {p q : ℕ → ℝ → ℂ}

theorem local_uniform (hd : ∀ i, DifferentiableOn ℂ (u i) (disk R))
    (hb : ∀ i, Bound R M (u i)) (hf : ∀ z ∈ disk R, Tendsto (fun i => u i z) tail (𝓝 (F z))) :
    TendstoLocallyUniformlyOn u F tail (disk R) := by
  refine Metric.tendstoLocallyUniformlyOn_iff.mpr ?_
  intro ε hε x hx
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (Metric.isOpen_ball.mem_nhds hx)
  have hh : Tendsto (fun y => 2*M/r * dist y x) (𝓝 x) (𝓝 0) := by
    simpa using ((show Tendsto (fun y : ℂ => y) (𝓝 x) (𝓝 x) from tendsto_id).dist (tendsto_const_nhds (x:=x))).const_mul (2*M/r)
  have ht : ∀ᶠ y in 𝓝 x, 2*M/r * dist y x < ε/4 := hh.eventually (gt_mem_nhds (by positivity))
  refine ⟨Metric.ball x r ∩ {y | 2*M/r * dist y x < ε/4},
    mem_nhdsWithin_of_mem_nhds (inter_mem (ball_mem_nhds x hr) ht),?_⟩
  filter_upwards [Metric.tendsto_nhds.mp (hf x hx) (ε/4) (by positivity)] with i hi
  rintro y ⟨hy,he⟩
  have hv (j : ℕ) : dist (u j y) (u j x) ≤ ε/4 :=
    (move (hd j) (hb j) hr hs hy).trans (le_of_lt he)
  have hk := le_of_tendsto_of_tendsto' ((hf y (hs hy)).dist (hf x hx)) tendsto_const_nhds hv
  rw [dist_comm (F y)]
  linarith only [hε,hk,hi,hv i,dist_triangle (u i y) (u i x) (F y),
    dist_triangle (u i x) (F x) (F y),dist_comm (F x) (F y)]

theorem compact (hp : ∀ i, Ext R (p i) (u i)) (hb : ∀ i, Bound R M (u i))
    (hf : ∀ t, |t| < R → Tendsto (fun i => p i t) atTop (𝓝 (f t))) :
    ∃ F, Ext R f F ∧ ∀ z ∈ disk R, Tendsto (fun i => u i z) tail (𝓝 (F z)) := by
  obtain ⟨F,h⟩ := point_limit hb
  have hu := local_uniform (fun i => (hp i).1) hb h
  refine ⟨F,⟨hu.differentiableOn (Eventually.of_forall fun i => (hp i).1) Metric.isOpen_ball,?_⟩,h⟩
  intro t ht
  apply tendsto_nhds_unique (h t (by simpa [disk] using ht))
  exact ((hf t ht).mono_left tail_le).congr' (Eventually.of_forall fun i => ((hp i).2 t ht).symm)


end Air
end Plaquette
