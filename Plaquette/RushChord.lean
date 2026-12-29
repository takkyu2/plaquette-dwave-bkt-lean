module

public import Plaquette.RushEndgame
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The phase difference of one electron stays bounded away from zero also at the odd parity point. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Charge
open Matrix NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {ι κ J : Type} [Fintype κ] [DecidableEq κ]
  {A B C D X Y W H : CM κ} {K R a b t u v : ℝ} {s : Bool} {z : ℂ}

def phase (t : ℝ) := Complex.exp (↑t * Complex.I)

theorem phase_norm (t : ℝ) : ‖phase t‖ = 1 := by simp [phase,Complex.norm_exp]
theorem phase_add (t u : ℝ) : phase (t+u) = phase t * phase u := by
  rw [phase,phase,phase,Complex.ofReal_add,add_mul,Complex.exp_add]
theorem phase_neg (t : ℝ) : phase (-t) = star (phase t) := by
  rw [phase,phase,Complex.star_def,← Complex.exp_conj]
  simp

theorem chord (t : ℝ) : ‖1-phase t‖^2 = 2-2*Real.cos t := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp [phase,Complex.exp_re,Complex.exp_im]
  nlinarith [Real.sin_sq_add_cos_sq t]

theorem away (ht : |t| ≤ Real.pi) : |t| ≤ 2*‖1-phase t‖ := by
  have hh := Real.mul_le_sin (x:=|t|/2) (by positivity) (by linarith)
  have hv : |t|/4 ≤ Real.sin (|t|/2) := by
    refine le_trans ?_ hh
    have hc : 1/2 ≤ 2/Real.pi := (le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_four])
    linarith [mul_le_mul_of_nonneg_right hc (div_nonneg (abs_nonneg t) (by norm_num : (0:ℝ) ≤ 2))]
  have he : Real.cos t = 2*Real.cos (|t|/2)^2-1 := by
    rw [← Real.cos_two_mul,show 2*(|t|/2)=|t| by ring,Real.cos_abs]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,chord,he]
  nlinarith [sq_abs t,Real.sin_sq_add_cos_sq (|t|/2),
    pow_le_pow_left₀ (by positivity : 0 ≤ |t|/4) hv 2]

end Charge
end Plaquette
