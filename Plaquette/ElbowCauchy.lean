module

public import Plaquette.BoughTube
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! A universal derivative estimate for a ratio of sectors on the shrinking disk. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Elbow
open Filter Topology Harmonic Seed.Coat Coarse.Choices Polymer Veil Arbor
open scoped Classical
variable {n d D i : ℕ} {a b r t : ℝ} {x y : Site n} {e f : Bond n}
  {A B S T : Part n} {u v j : Current n}
open Metric Coarse.Sky
variable {R₀ L : ℝ} {f g : ℝ → ℝ}

theorem quotient_bound (hr : 0 < R₀) (h₀ : f 0 ≠ 0)
    (h : Air.Pair R₀ L 2 (fun x => (f x:ℂ)) (fun x => (g x:ℂ)))
    (hd : HasDerivAt (fun x => g x / f x) r 0) : |r| ≤ 4 / R₀ := by
  obtain ⟨F,G,hf,hg,he⟩ := h
  have hp : 0 < ‖F 0‖ := by
    have hh := hf.2 0 (by simpa)
    rw [Complex.ofReal_zero] at hh
    rw [hh,Complex.norm_real,Real.norm_eq_abs]
    exact abs_pos.mpr h₀
  have hn (z : ℂ) (hz : z ∈ disk R₀) : F z ≠ 0 := by
    intro hu
    have hv := (he z hz).1
    rw [hu,norm_zero,mul_zero] at hv
    exact hp.not_ge hv
  let H : ℂ → ℂ := fun z => G z / F z
  have hh : DifferentiableOn ℂ H (disk R₀) := hg.1.div hf.1 hn
  have hD : DiffContOnCl ℂ H (Metric.ball 0 (R₀/2)) := by
    have hx : closure (Metric.ball (0:ℂ) (R₀/2)) ⊆ disk R₀ :=
      closure_ball_subset_closedBall.trans (closedBall_subset_ball (half_lt_self hr))
    exact ⟨hh.mono (ball_subset_ball (half_le_self hr.le)),hh.continuousOn.mono hx⟩
  have hb : ‖deriv H 0‖ ≤ 2 / (R₀/2) := by
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hr) hD
    intro z hz
    have hx : z ∈ disk R₀ := (closedBall_subset_ball (half_lt_self hr)) (sphere_subset_closedBall hz)
    rw [show H z = G z / F z from rfl,norm_div,div_le_iff₀ (norm_pos_iff.mpr (hn z hx))]
    exact (he z hx).2.2
  have hx : DifferentiableAt ℂ H ((0:ℝ):ℂ) :=
    hh.differentiableAt (isOpen_ball.mem_nhds (by simpa using hr))
  have hy : HasDerivAt (fun x => g x / f x) (deriv H ((0:ℝ):ℂ)).re 0 := by
    refine hx.hasDerivAt.real_of_complex.congr_of_eventuallyEq ?_
    filter_upwards [Bough.abs_small hr] with x he
    simp only [H,hg.2 _ he,hf.2 _ he,← Complex.ofReal_div,Complex.ofReal_re]
  rw [hd.unique hy,Complex.ofReal_zero]
  exact (Complex.abs_re_le_norm _).trans (hb.trans_eq (by ring))

end Elbow
end Plaquette
