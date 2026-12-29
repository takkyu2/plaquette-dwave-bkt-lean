module

public import Plaquette.CloudLog
public import Plaquette.CloudSlope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Remove the linear tilt at an interior real minimum of the log-generating function. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Cloud
open Filter Topology Metric Coarse.Sky
variable {F f g p : ℂ → ℂ} {x y z : ℂ} {R M A B S t : ℝ} {k n : ℕ}

structure Input (R M : ℝ) (k : ℕ) (F : ℂ → ℂ) : Prop where
  radius : 0 < R
  cost : 0 < M
  smooth : DifferentiableOn ℂ F (disk R)
  unit : 0 < (F 0).re
  phase : (F 0).im = 0
  safe : ∀ z ∈ disk R, F z ≠ 0
  upper : ∀ z ∈ disk R, ‖F z‖ ≤ Real.exp M * ‖F 0‖
  minimum : ∀ᶠ t : ℝ in 𝓝 0, (F t).im = 0 ∧
      Real.log (F 0).re ≤ Real.log (F t).re - k*t

structure LogData (F f : ℂ → ℂ) (k : ℕ) (R M : ℝ) : Prop where
  smooth : DifferentiableOn ℂ f (disk R)
  origin : f 0 = 0
  real : RealGerm f
  lin : dslope f 0 0 = k
  upper : ∀ z ∈ disk R, (f z).re ≤ M
  equals : ∀ z ∈ disk R, Complex.exp (f z) = F z / F 0

theorem germ (h : Input R M k F)
    (hf : DifferentiableOn ℂ f (disk R)) (ho : f 0 = 0)
    (he : ∀ z ∈ disk R, Complex.exp (f z) = F z / F 0) :
    ∀ᶠ t : ℝ in 𝓝 0, (f t).im = 0 ∧ k*t ≤ (f t).re := by
  have h₀ : disk R ∈ 𝓝 0 := ball_mem_nhds _ h.radius
  have ht : Tendsto Complex.ofReal (𝓝 0) (𝓝 0) := by
    simpa using Complex.continuous_ofReal.tendsto 0
  have hp := ht.eventually ((Complex.continuous_re.continuousAt.tendsto.comp
    (h.smooth.continuousOn.continuousAt h₀).tendsto).eventually (lt_mem_nhds h.unit))
  filter_upwards [hp,ht.eventually (cut (hf.continuousOn.continuousAt h₀)),h.minimum,
    ht.eventually h₀] with t hpos hh hv hm
  have hz : F t = ((F t).re:ℂ) := Complex.ext rfl hv.1
  have hy : F 0 = ((F 0).re:ℂ) := Complex.ext rfl h.phase
  have hpos' : 0 < (F t).re := hpos
  rw [ho,sub_zero,he _ hm,hz,hy,← Complex.ofReal_div,← Complex.ofReal_log
    (div_pos hpos' h.unit).le,Real.log_div hpos'.ne' h.unit.ne'] at hh
  rw [← hh,Complex.ofReal_im,Complex.ofReal_re]
  exact ⟨rfl,by linarith [hv.2]⟩

end Cloud
end Plaquette
