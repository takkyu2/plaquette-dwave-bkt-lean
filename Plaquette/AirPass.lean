module

public import Plaquette.AirNormal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Relative bounds on two holomorphic traces are closed under convergence on the real diameter. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Air
open Filter Topology Metric Coarse.Sky
variable {R r B A M L : ℝ} {F G : ℂ → ℂ} {f g : ℝ → ℂ} {x y z : ℂ}
    {u v : ℕ → ℂ → ℂ} {p q : ℕ → ℝ → ℂ}

theorem Pair.pass (hr : 0 < R) (h : ∀ i, Pair R L B (p i) (q i))
    (hf : ∀ t, |t| < R → Tendsto (fun i => p i t) atTop (𝓝 (f t)))
    (hg : ∀ t, |t| < R → Tendsto (fun i => q i t) atTop (𝓝 (g t))) :
    Pair R L B f g := by
  unfold Pair at h
  choose u v he ha hh using h
  have h₀ := hf 0 (by simpa)
  obtain ⟨M,hM⟩ := h₀.norm.bddAbove_range
  have hm (i : ℕ) : ‖u i 0‖ ≤ M := by
    have hd := (he i).2 0 (by simpa)
    rw [Complex.ofReal_zero] at hd
    rw [hd]; exact hM (Set.mem_range_self i)
  have hu (i : ℕ) : Bound R (|L| * M) (u i) := by
    intro z hz
    refine (hh i z hz).2.1.trans ?_
    exact mul_le_mul (le_abs_self _) (hm i) (norm_nonneg _) (abs_nonneg _)
  have hv (i : ℕ) : Bound R (|B| * (|L| * M)) (v i) := by
    intro z hz
    exact (hh i z hz).2.2.trans
      (mul_le_mul (le_abs_self B) (hu i z hz) (norm_nonneg _) (abs_nonneg _))
  obtain ⟨F,hF,ht⟩ := compact he hu hf
  obtain ⟨G,hG,hv⟩ := compact ha hv hg
  refine ⟨F,G,hF,hG,fun z hz => ?_⟩
  have h₁ := (ht _ (mem_ball_self hr)).norm
  have h₂ := (ht z hz).norm
  have h₃ := (hv z hz).norm
  exact ⟨le_of_tendsto_of_tendsto' h₁ (h₂.const_mul L) fun i => (hh i z hz).1,
    le_of_tendsto_of_tendsto' h₂ (h₁.const_mul L) fun i => (hh i z hz).2.1,
    le_of_tendsto_of_tendsto' h₃ (h₂.const_mul B) fun i => (hh i z hz).2.2⟩

theorem Pair.scale (h : Pair R L B f g) (u v : ℂ) (hv : ‖v‖ ≤ ‖u‖) :
    Pair R L B (fun t => u*f t) (fun t => v*g t) := by
  obtain ⟨F,G,hf,hg,h⟩ := h
  refine ⟨fun z => u*F z,fun z => v*G z,⟨(differentiableOn_const _).mul hf.1,
    fun t ht => by dsimp only;rw [hf.2 _ ht]⟩,⟨(differentiableOn_const _).mul hg.1,
    fun t ht => by dsimp only;rw [hg.2 _ ht]⟩,?_⟩
  intro z hz
  obtain ⟨ha,hb,hc⟩ := h z hz
  simp only [norm_mul,mul_left_comm L ‖u‖,mul_left_comm B ‖u‖]
  exact ⟨mul_le_mul_of_nonneg_left ha (norm_nonneg _),
    mul_le_mul_of_nonneg_left hb (norm_nonneg _),
    (mul_le_mul_of_nonneg_right hv (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hc (norm_nonneg _))⟩


end Air
end Plaquette
