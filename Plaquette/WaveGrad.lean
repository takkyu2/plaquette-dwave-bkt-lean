module

public import Plaquette.HalfPhase
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Exact differentiation in the pair angle. Both signs of every exponential moment are available. -/
@[expose] public section
noncomputable section
open Finset Filter Topology
namespace Plaquette
namespace Harmonic


open Metric
variable {F : ℂ → ℂ} {a : ℤ → ℂ}

theorem Wave.tilt (h : Wave F a) (s : ℝ) :
    Summable (fun m : ℤ => Real.exp (s*m) * ‖a m‖) := by
  have hs := (h (-2*Complex.I*s)).summable.norm
  have he : -((-2*Complex.I*s).im / 2) = s := by simp [Complex.mul_im]; ring
  simpa only [norm_mul,Complex.norm_exp,tone_re,he] using hs

theorem Wave.weighted (h : Wave F a) (s : ℝ) :
    Summable (fun m : ℤ => Real.exp (s*|(m:ℝ)|) * ‖a m‖) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ ((h.tilt s).add (h.tilt (-s)))
  intro m
  by_cases hm : 0 ≤ (m:ℝ)
  · rw [abs_of_nonneg hm]
    exact le_add_of_nonneg_right (by positivity)
  rw [abs_of_neg (lt_of_not_ge hm),mul_neg,← neg_mul]
  exact le_add_of_nonneg_left (by positivity)

theorem tone_norm (m : ℤ) : ‖tone m‖ = |(m:ℝ)| / 2 := by
  simp [tone]
  ring

theorem tone_cost (m : ℤ) (a : ℂ) {R : ℝ} {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖Complex.exp (z * tone m) * (tone m * a)‖ ≤ Real.exp ((R+1)*|(m:ℝ)|) * ‖a‖ := by
  have hh : (z * tone m).re ≤ R * |(m:ℝ)| := by
    refine (Complex.re_le_norm _).trans ((norm_mul ..).le.trans ?_)
    rw [tone_norm]
    exact mul_le_mul hz (by linarith [abs_nonneg (m:ℝ)]) (by positivity) ((norm_nonneg _).trans hz)
  rw [norm_mul,norm_mul,Complex.norm_exp,tone_norm,add_mul,one_mul,Real.exp_add,← mul_assoc]
  refine mul_le_mul_of_nonneg_right (mul_le_mul (Real.exp_le_exp.mpr hh) ?_ (by positivity)
    (Real.exp_pos _).le) (norm_nonneg _)
  linarith [abs_nonneg (m:ℝ),Real.add_one_le_exp |(m:ℝ)|]

theorem Wave.derivative (h : Wave F a) : Wave (deriv F) (fun m => tone m * a m) := by
  intro z
  let R := ‖z‖+1
  have hz : z ∈ ball (0:ℂ) R := mem_ball.mpr (by rw [dist_zero_right]; unfold R; linarith)
  let g := fun (m : ℤ) (y : ℂ) => Complex.exp (y*tone m) * a m
  let g' := fun (m : ℤ) (y : ℂ) => Complex.exp (y*tone m) * (tone m * a m)
  have h₁ (m : ℤ) (y : ℂ) (_ : y ∈ ball (0:ℂ) R) : HasDerivAt (g m) (g' m y) y := by
    simpa [g,g',mul_assoc] using
      (((hasDerivAt_id' y).mul_const (tone m)).cexp.mul_const (a m))
  have h₂ (m : ℤ) (y : ℂ) (hy : y ∈ ball (0:ℂ) R) :
      ‖g' m y‖ ≤ Real.exp ((R+1)*|(m:ℝ)|) * ‖a m‖ :=
    tone_cost _ _ (by simpa using (mem_ball.mp hy).le)
  have h₃ := hasDerivAt_tsum_of_isPreconnected (h.weighted (R+1)) isOpen_ball
    (convex_ball (0:ℂ) R).isPreconnected h₁ h₂ hz (h z).summable hz
  have ht : (fun y => ∑' m, g m y) = F := funext fun y => (h y).tsum_eq
  rw [ht] at h₃
  rw [h₃.deriv]
  exact (Summable.of_norm_bounded (h.weighted (R+1)) (fun m => h₂ m z hz)).hasSum

end Harmonic
end Plaquette
