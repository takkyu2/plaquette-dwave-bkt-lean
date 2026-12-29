module

public import Plaquette.RushVary
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Control the summed variation in the other argument by reversing real time. -/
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

variable [Fintype J] [Nonempty κ] {E : J → CM κ}
theorem inner_cost (h : H.IsHermitian) (hr : BoundRate H E K) (hk : 0 ≤ K)
    (ha : 0 < a) (b : ℝ) (s : Bool) (Y : CM κ) :
    variation E s (smooth a b H Y) ≤ cost b (K*a) * variation E s Y := by
  let L (i : J) := reaction s (E i)
  have hi (i : J) : Integrable (fun t => ‖L i (trail a b H Y t)‖) :=
    ((L i).toContinuousLinearMap.integrable_comp (trail_int h a b _)).norm
  have hr' (i : J) : ‖kick s (E i) (smooth a b H Y)‖ ≤ ∫ t, ‖L i (trail a b H Y t)‖ := by
    rw [kick_flip]
    change ‖L i _‖ ≤ _
    rw [smooth_commute h]
    exact norm_integral_le_integral_norm ..
  refine (sum_le_sum (s:=univ) fun i _ => hr' i).trans ?_
  rw [← integral_finsetSum _ (fun i _ => hi i),cost,← integral_const_mul,← integral_mul_const]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sum_nonneg fun _ _ => norm_nonneg _)
    (((budget_int _).const_mul _).mul_const _) (Eventually.of_forall fun t => ?_)
  simp only [L,variation,trail,reaction,LinearMap.coe_mk,AddHom.coe_mk,kick_scale,norm_smul,
    kernel_norm,← Finset.mul_sum]
  have hv := hr.grow h hk s Y (-(a*t))
  rw [vary_back h,neg_neg,abs_neg,abs_mul,abs_of_pos ha] at hv
  simp_rw [kick_flip s (act H (a*t) Y)]
  refine (mul_le_mul_of_nonneg_left hv
    (mul_nonneg (bill_pos b).le (density_pos t).le)).trans_eq ?_
  rw [mul_assoc K]
  unfold variation
  ring

end Charge
end Plaquette
