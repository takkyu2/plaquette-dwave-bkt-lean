module

public import Plaquette.RushInt
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The time smearings are uniformly bounded, for either value of the thermal shift. -/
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

def trail (a b : ℝ) (H X : CM κ) (t : ℝ) := kernel b t • act H (a*t) X
def smooth (a b : ℝ) (H X : CM κ) := ∫ t, trail a b H X t
theorem trail_cts (a b : ℝ) (H X : CM κ) : Continuous (trail a b H X) := by
  have hh := continuous_iff_continuousAt.mpr (fun u => (speed H X u).continuousAt)
  exact (kernel_cts _).smul (hh.comp ((continuous_const (y:=a)).mul continuous_id'))

variable [Nonempty κ]
theorem trail_norm (h : H.IsHermitian) (a b : ℝ) (X : CM κ) (t : ℝ) :
    ‖trail a b H X t‖ = bill b * density t * ‖X‖ := by
  rw [trail,norm_smul,kernel_norm,act_norm h]

theorem trail_int (h : H.IsHermitian) (a b : ℝ) (X : CM κ) :
    Integrable (trail a b H X) := by
  refine ((density_int.const_mul (bill b)).mul_const ‖X‖).mono'
    (trail_cts ..).aestronglyMeasurable ?_
  exact Eventually.of_forall fun _ => (trail_norm h ..).le

theorem smooth_norm (h : H.IsHermitian) (a b : ℝ) (X : CM κ) :
    ‖smooth a b H X‖ ≤ Real.exp (b^2) * ‖X‖ := by
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp_rw [trail_norm h]
  rw [integral_mul_const,integral_const_mul,mass,bill,mul_comm _ (Real.exp _),
    mul_assoc _ root⁻¹ root,inv_mul_cancel₀ root_pos.ne',mul_one]

theorem smooth_commute (h : H.IsHermitian) {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [CompleteSpace V] (L : CM κ →ₗ[ℂ] V) (a b : ℝ) (X : CM κ) :
    L (smooth a b H X) = ∫ t, L (trail a b H X t) :=
  (L.toContinuousLinearMap.integral_comp_comm (trail_int h a b X)).symm

end Charge
end Plaquette
