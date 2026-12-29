module

public import Plaquette.AirMode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Locally extend the scalar one-cell parameters and recenter their disks. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Air
open Filter Topology Metric Coarse.Sky
variable {R r B A M L : ℝ} {F G : ℂ → ℂ} {f g : ℝ → ℂ} {x y z : ℂ}
    {u v : ℕ → ℂ → ℂ} {p q : ℕ → ℝ → ℂ}

variable {a b s t : ℝ} {h k : ℝ → ℝ}

def Germ (a : ℝ) (h : ℝ → ℝ) :=
  ∃ F : ℂ → ℂ, (∀ᶠ z in 𝓝 (0:ℂ), DifferentiableAt ℂ F z) ∧
    ∀ᶠ t : ℝ in 𝓝 0, F t = (h (a+t):ℂ)

def Holds (a R M : ℝ) (h : ℝ → ℝ) := Box R M (fun t => (h (a+t):ℂ))

theorem Holds.germ (hh : Holds a R M h) (hr : 0 < R) : Germ a h := by
  obtain ⟨F,hf,_⟩ := hh
  refine ⟨F,?_,?_⟩
  · filter_upwards [ball_mem_nhds (0:ℂ) hr] with z hz
    exact hf.1.differentiableAt (isOpen_ball.mem_nhds hz)
  filter_upwards [ball_mem_nhds (0:ℝ) hr] with t ht
  exact hf.2 _ (by simpa [Metric.mem_ball] using ht)

theorem Germ.hold (hh : Germ a h) : ∃ M ≥ 1, ∀ᶠ r : ℝ in 𝓝[>] 0, Holds a r M h := by
  obtain ⟨F,hd,he⟩ := hh
  have hp := hd.self_of_nhds
  have hu : ∀ᶠ z in 𝓝 (0:ℂ), ‖F z‖ < ‖F 0‖+1 :=
    hp.continuousAt.norm.eventually (gt_mem_nhds (by linarith))
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (hd.and hu)
  obtain ⟨s,h₁,h₂⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨‖F 0‖+1,by linarith [norm_nonneg (F 0)],?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h₁)] with t ht ht'
  have ht₀ : t < r := ht
  refine ⟨F,⟨fun z hz => (hs (ball_subset_ball ht₀.le hz)).1.differentiableWithinAt,
    fun y hy => h₂ (by simpa [Metric.mem_ball] using hy.trans (show t < s from ht'))⟩,
    fun z hz => (hs (ball_subset_ball ht₀.le hz)).2.le⟩

theorem Holds.slide (hh : Holds a R M h) (hs : |s| + r ≤ R) : Holds (a+s) r M h := by
  obtain ⟨F,hf,hb⟩ := hh
  have hm : Set.MapsTo (fun z : ℂ => (s:ℂ)+z) (disk r) (disk R) := by
    intro z hz
    simp only [disk,mem_ball,dist_zero_right] at *
    exact (norm_add_le ..).trans_lt (by rw [Complex.norm_real,Real.norm_eq_abs];linarith)
  refine ⟨fun z => F (s+z),⟨hf.1.comp (by fun_prop) hm,?_⟩,fun z hz => hb _ (hm hz)⟩
  intro y hy
  dsimp only
  rw [← Complex.ofReal_add,hf.2 _ ((abs_add_le s y).trans_lt (by linarith)),add_assoc]

theorem Germ.const (b : ℝ) : Germ a (fun _ => b) :=
  ⟨fun _ => b,Eventually.of_forall fun _ => differentiableAt_const _,Eventually.of_forall fun _ => rfl⟩

theorem Germ.id (a : ℝ) : Germ a (fun t => t) :=
  ⟨fun z => (a:ℂ)+z,Eventually.of_forall fun _ => by fun_prop,
    Eventually.of_forall fun _ => by simp⟩

end Air
end Plaquette
