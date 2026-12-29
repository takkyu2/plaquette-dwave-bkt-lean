module

public import Plaquette.DuplexMean
public import Plaquette.WakeBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Both seams of the actual electronic trace, with all odd winding sectors retained. -/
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


open Wake (price ray zRatio Pure)
def fieldPair (t u : ℝ) := spike false (t:ℂ) + spike true (u:ℂ)

theorem both_rays (t u : ℝ) :
    traceField (angles (fieldPair t u)) = ray (ray (0:LinkField n) false t) true u := by
  rw [ray,ray,zero_add,← angle_spike,← angle_spike]
  funext e
  simp only [traceField,angles,fieldPair,Pi.add_apply,mul_add,add_smul]

theorem joint_term (t u : ℝ) (w : Winding) (z : ℝ) :
    (Complex.exp (phase w (fieldPair t u)) * (z:ℂ)).re = jointWave t u w * z := by
  rw [fieldPair,phase_plus,phase_spike,phase_spike,Complex.mul_re,Complex.ofReal_im,
    Complex.ofReal_re,mul_zero,sub_zero,Complex.exp_re,tone,tone,jointWave]
  rw [show (t:ℂ)*(Complex.I/2*(w false:ℂ)) + (u:ℂ)*(Complex.I/2*(w true:ℂ)) =
    (↑(((w false:ℝ)/2)*t+((w true:ℝ)/2)*u):ℂ)*Complex.I by push_cast;ring]
  simp

theorem joint_value (hk : valid (Mode n P) k) (β t u : ℝ) :
    test G k β n (jointWave t u) =
      zRatio G k β (ray (ray (0:LinkField n) false t) true u) / Z k (H G n) β := by
  have hh := Complex.hasSum_re (projected G k β hk (1:RealOp P n k) (fieldPair t u))
  simp only [joint_term,both_rays] at hh
  simp only [test,emptyW,joint,← mul_div_assoc,tsum_div_const,hh.tsum_eq]
  rfl

theorem joint_log (hk : valid (Mode n P) k) (β t u : ℝ) :
    price G n k β t u - price G n k β 0 0 =
      (-β⁻¹) * Real.log (test G k β n (jointWave t u)) := by
  let := sector_nonempty hk
  have hp : Pure (0:LinkField n) := by intro e;simp
  have hz : 0 < zRatio G k β (ray (ray (0:LinkField n) false t) true u) :=
    Wake.pos (localGen_symm ..) ((hp.ray false t).ray true u) _
  have he : zRatio G k β (ray (ray (0:LinkField n) false 0) true 0) = Z k (H G n) β := by
    have hu := congrArg Complex.re (phaseZ_zero G n k β false)
    simpa only [zRatio,ray,phaseZ,twistedTrace,Complex.ofReal_zero,zero_smul,zero_add,
      Complex.ofReal_re] using hu
  rw [joint_value hk,Real.log_div hz.ne' (Z_pos G hk β).ne',mul_sub,Wake.price,Wake.price,he]

end SpinWave
end Plaquette
