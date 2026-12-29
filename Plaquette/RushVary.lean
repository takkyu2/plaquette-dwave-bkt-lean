module

public import Plaquette.RushSmooth
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Thermal smearing preserves summed commutator control in both parities. -/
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

def reaction (s : Bool) (Y : CM κ) : CM κ →ₗ[ℂ] CM κ where
  toFun X := kick s X Y
  map_add' X W := by cases s <;> simp [mul_add,add_mul] <;> abel
  map_smul' c X := kick_scale ..

variable [Fintype J] [Nonempty κ] {E : J → CM κ}
theorem moved_cost (h : H.IsHermitian) (hr : BoundRate H E K) (hk : 0 ≤ K)
    (ha : 0 < a) (b : ℝ) (s : Bool) (Y : CM κ) :
    variation (fun i => smooth a b H (E i)) s Y ≤ cost b (K*a) * variation E s Y := by
  let L := reaction s Y
  have hi (i : J) : Integrable (fun t => ‖L (trail a b H (E i) t)‖) :=
    (L.toContinuousLinearMap.integrable_comp (trail_int h a b _)).norm
  have hr' (X : CM κ) : ‖kick s (smooth a b H X) Y‖ ≤ ∫ t, ‖L (trail a b H X t)‖ := by
    change ‖L _‖ ≤ _
    rw [smooth_commute h]
    exact norm_integral_le_integral_norm ..
  refine (sum_le_sum (s:=univ) fun i _ => hr' (E i)).trans ?_
  rw [← integral_finsetSum _ (fun i _ => hi i),cost,← integral_const_mul,← integral_mul_const]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sum_nonneg fun _ _ => norm_nonneg _)
    (((budget_int _).const_mul _).mul_const _) (Eventually.of_forall fun t => ?_)
  simp only [L,variation,trail,reaction,LinearMap.coe_mk,AddHom.coe_mk,kick_scale,norm_smul,
    kernel_norm,← Finset.mul_sum]
  have hv := hr.grow h hk s Y (a*t)
  rw [abs_mul,abs_of_pos ha] at hv
  refine (mul_le_mul_of_nonneg_left hv
    (mul_nonneg (bill_pos b).le (density_pos t).le)).trans_eq ?_
  rw [mul_assoc K]
  unfold variation
  ring

end Charge
end Plaquette
