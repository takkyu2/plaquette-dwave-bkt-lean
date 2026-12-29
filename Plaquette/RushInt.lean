module

public import Plaquette.RushKernel
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Integrable majorants for the smearing kernel, including the summed real-time variation. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Charge
open Matrix NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {ι κ J : Type} [Fintype κ] [DecidableEq κ]
  {A B C D X Y W H : CM κ} {K R a b t u v : ℝ} {s : Bool} {z : ℂ}

open MeasureTheory

theorem kernel_cts (b : ℝ) : Continuous (kernel b) := by unfold kernel; fun_prop
theorem mass : ∫ x : ℝ, density x = root := by simpa [root,density] using integral_gaussian 1
theorem density_int : Integrable density := integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1)
theorem first_int : Integrable (fun x => |x| * density x) := by
  have hh := (integrable_mul_exp_neg_mul_sq (by norm_num : (0:ℝ)<1)).norm
  simpa only [density,Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)] using hh
theorem bill_int (b : ℝ) : Integrable (kernel b) := by
  refine (density_int.const_mul (bill b)).mono' (kernel_cts b).aestronglyMeasurable ?_
  exact Eventually.of_forall fun _ => (kernel_norm ..).le

theorem budget_int (p : ℝ) : Integrable (fun x : ℝ => density x * Real.exp (p*|x|)) := by
  have hi := integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/2)
  refine (hi.const_mul (Real.exp (p^2/2))).mono' (Continuous.aestronglyMeasurable (by unfold density;fun_prop)) ?_
  apply Eventually.of_forall
  intro x
  rw [density,Real.norm_eq_abs,abs_of_pos (by positivity),← Real.exp_add,← Real.exp_add,
    Real.exp_le_exp]
  nlinarith [sq_abs x,sq_nonneg (p-|x|)]

def cost (b p : ℝ) := bill b * ∫ x : ℝ, density x * Real.exp (p*|x|)

theorem cost_nn (b p : ℝ) : 0 ≤ cost b p :=
  mul_nonneg (bill_pos b).le (integral_nonneg fun _ => mul_nonneg
    (density_pos _).le (Real.exp_pos _).le)

end Charge
end Plaquette
