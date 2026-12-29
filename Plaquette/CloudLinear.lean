module

public import Plaquette.CloudInput
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The stationary log has the prescribed real derivative. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Cloud
open Filter Topology Metric Coarse.Sky
variable {F f g p : ℂ → ℂ} {x y z : ℂ} {R M A B S t : ℝ} {k n : ℕ}

theorem Input.log (h : Input R M k F) : ∃ f, LogData F f k R M := by
  obtain ⟨f,hf,ho,he⟩ := takeLog h.radius h.smooth h.safe
  have h₀ : (0:ℂ) ∈ disk R := mem_ball_self h.radius
  have h₁ := germ h hf ho he
  have hr : RealGerm f := h₁.mono fun _ hx => hx.1
  refine ⟨f,hf,ho,hr,?_,?_,he⟩
  · have hh : IsLocalMin (fun t : ℝ => (f t).re - k*t) 0 := by
      filter_upwards [h₁] with t ht
      simp [ho,ht.2]
    have hx : HasDerivAt f (deriv f 0) ↑(0:ℝ) := by
      rw [Complex.ofReal_zero]
      exact (hf.differentiableAt (ball_mem_nhds _ h.radius)).hasDerivAt
    have ht := hh.hasDerivAt_eq_zero
      (hx.real_of_complex.sub ((hasDerivAt_id' (0:ℝ)).const_mul (k:ℝ)))
    apply Complex.ext
    · simpa only [dslope_same,Complex.natCast_re,mul_one,sub_eq_zero] using
        (show (dslope f 0 0).re-k*1=0 by rw [dslope_same];exact ht)
    simpa using (hr.d hf h.radius).self_of_nhds
  intro z hz
  have hp : 0 < ‖F 0‖ := norm_pos_iff.mpr (h.safe _ h₀)
  rw [← Real.exp_le_exp,← Complex.norm_exp,he _ hz,norm_div,div_le_iff₀ hp]
  exact h.upper _ hz

theorem LogData.cap (h : LogData F f k R M) (hr : 0 < R) (hm : 0 < M)
    (hz : z ∈ disk (R/2)) : ‖f z‖ ≤ 2*M := by
  have he := mem_ball_zero_iff.mp hz
  have hu : z ∈ disk R := mem_ball_zero_iff.mpr (by linarith)
  have h₁ : Set.MapsTo f (Metric.ball 0 R) {z | z.re ≤ M} := fun _ hx => h.upper _ hx
  exact (Complex.borelCaratheodory_zero hm h.smooth h₁ hr hu h.origin).trans
    ((div_le_iff₀ (by linarith : 0 < R-‖z‖)).mpr (mul_le_mul_of_nonneg_left (by linarith)
      (by positivity)))

end Cloud
end Plaquette
