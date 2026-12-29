module

public import Plaquette.LaceTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Read the normalized physical trace at an arbitrary real pair angle. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace SpinWave
open Filter Topology PairLimit Height
set_option synthInstance.maxSize 4096

open Harmonic Flux
variable {K L β r s t u ε a : ℝ}

open Horizon
variable {n : ℕ} {f : Winding → ℝ}
  {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]
  {G : Cell P I E} {k : Option ℕ}


def wave (i : Bool) (t : ℝ) (w : Winding) := Real.cos (((w i:ℝ)/2)*t)
theorem wave_unit (i : Bool) (t : ℝ) : UnitTest (wave i t) := fun _ => Real.abs_cos_le_one _

theorem wave_mean (hK : 0 < K) (i : Bool) (t : ℝ) :
    mean K (wave i t) = curve K t := by
  have hh := angular_sum hK t
  have ht := single_sum hK
  have hs := (view i).hasSum_iff.mpr
    (hh.hasSum.mul ht.hasSum (summable_mul_of_summable_norm hh.norm ht.norm))
  have hw : HasSum (fun w => wave i t (twice w) * shape K w)
      ((∑' j, modulated K t j)*theta K) := by
    refine hs.congr_fun fun w => ?_
    rw [factor_shape i,wave,twice]
    simp [view,modulated,mul_assoc]
  rw [mean,hw.tsum_eq,curve]
  have hp := theta_pos hK
  unfold modulated
  field_simp
  simp only [mul_comm]

theorem wave_term (i : Bool) (t : ℝ) (w : Winding) (z : ℝ) :
    (Complex.exp (phase w (spike i t)) * (z:ℂ)).re = wave i t w * z := by
  rw [phase_spike,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,mul_zero,sub_zero,
    Complex.exp_re,tone,wave]
  rw [show (t:ℂ)*(Complex.I/2*(w i:ℂ)) =
    (↑(((w i:ℝ)/2)*t):ℂ)*Complex.I by push_cast; ring]
  simp

theorem wave_value (hk : valid (Mode n P) k) (β : ℝ) (i : Bool) (t : ℝ) :
    test G k β n (wave i t) = (phaseZ G n k β i t).re / Z k (H G n) β := by
  have hh := Complex.hasSum_re (projected G k β hk (1:RealOp P n k) (spike i t))
  simp only [wave_term,angle_spike] at hh
  simp only [test,emptyW,joint,← mul_div_assoc,tsum_div_const,hh.tsum_eq]
  rfl

end SpinWave
end Plaquette
