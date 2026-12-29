module

public import Plaquette.AirUltra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Real Taylor coefficients and a holomorphic divided difference on an open disk. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Cloud
open Filter Topology Metric Coarse.Sky
variable {F f g p : ℂ → ℂ} {x y z : ℂ} {R M A B S t : ℝ} {k n : ℕ}

def RealGerm (f : ℂ → ℂ) := ∀ᶠ t : ℝ in 𝓝 0, (f t).im = 0

theorem dz (f : ℂ → ℂ) (z : ℂ) : z * dslope f 0 z = f z - f 0 := by
  simpa only [sub_zero,smul_eq_mul] using sub_smul_dslope f 0 z

theorem RealGerm.d (h : RealGerm f) (hd : DifferentiableOn ℂ f (disk R)) (hr : 0 < R) :
    RealGerm (dslope f 0) := by
  have hv : DifferentiableOn ℂ (dslope f 0) (disk R) :=
    (Complex.differentiableOn_dslope (ball_mem_nhds _ hr)).mpr hd
  have hp : (f 0).im = 0 := by simpa using h.self_of_nhds
  have ht : ∀ᶠ t : ℝ in 𝓝[≠] 0, (dslope f 0 ↑t).im = 0 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds h] with t ht he
    have he' := congrArg Complex.im (dz f (t:ℂ))
    rw [Complex.im_ofReal_mul,Complex.sub_im,hp,he,sub_zero] at he'
    exact (mul_eq_zero.mp he').resolve_left (by simpa using ht)
  have he : (dslope f 0 0).im = 0 := by
    have hh : Tendsto (fun t : ℝ => (dslope f 0 t).im) (𝓝[≠] 0) (𝓝 (dslope f 0 0).im) := by
      have hl := Complex.continuous_im.continuousAt.tendsto.comp
        ((hv.continuousOn.continuousAt (ball_mem_nhds _ hr)).tendsto.comp
          (show Tendsto Complex.ofReal (𝓝[≠] (0:ℝ)) (𝓝 0) by
            simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
              (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ))))
      exact hl
    exact tendsto_nhds_unique hh (tendsto_const_nhds.congr' (ht.mono fun _ e => e.symm))
  refine eventually_nhdsWithin_iff.mp ht |>.mono ?_
  intro x hx
  by_cases hn : x = 0
  · simpa [hn] using he
  exact hx hn

end Cloud
end Plaquette
