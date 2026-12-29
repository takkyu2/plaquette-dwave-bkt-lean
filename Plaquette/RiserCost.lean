module

public import Plaquette.RiserClimb
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Moving the extensive sum through all front factors costs only one power of the volume. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Charge
open Matrix NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {ι κ J : Type} [Fintype κ] [DecidableEq κ]
  {A B C D X Y W H : CM κ} {K R a b t u v : ℝ} {s : Bool} {z : ℂ}

namespace Ladder
variable {P Q U : CM κ} [Fintype ι] {E : ι × Bool → CM κ}

variable [Nonempty κ] (h : Fast H E K)
include h

theorem front_one (i : ι × Bool) : ‖front K H E i‖ ≤ 1 := by
  simpa [front] using (h.saved i 0).1

theorem sum_cost (s : Bool) :
    variation E false (flow H E K s) ≤ count ι * (2 * ceiling K ^ 2) := by
  obtain ⟨C,hc⟩ := h.kit
  rw [flow]
  refine (var_sum ..).trans (le_trans (b:=∑ _i : ι, 2 * ceiling K ^ 2) (sum_le_sum fun i _ => ?_) ?_)
  · have ht : Modest E (ceiling K) (E (i,s))ᴴ :=
      ⟨by rw [Matrix.l2_opNorm_conjTranspose];exact (h.norm _).trans hc.low,
       by rw [h.reflected];exact (h.var _).trans hc.low⟩
    exact (ht.product (hc.passed (i,s))).2
  simp [count]

theorem pass_cost (s : Bool) :
    ∑ i, ‖kick false (front K H E (i,s)) (flow H E K s)ᴴ‖ ≤
      count ι * (2 * ceiling K ^ 3) := by
  have hc : cost 0 (K*width K) ≤ ceiling K := by
    linarith [(costs K).2.2.1,cost_nn 0 (K*width K)]
  have hm : 0 ≤ ceiling K := by linarith [(costs K).1]
  have hv := moved_cost h.herm h.rate h.nn (width_pos h.nn) 0 false (flow H E K s)ᴴ
  rw [h.reflected] at hv
  refine le_trans ?_ (hv.trans ((mul_le_mul hc (sum_cost h s) (var_nn ..) hm).trans_eq ?_))
  · rw [variation,Fintype.sum_prod_type]
    exact sum_le_sum fun i _ => single_le_sum (f:=fun t => ‖kick false
      (front K H E (i,t)) (flow H E K s)ᴴ‖) (fun _ _ => norm_nonneg _) (mem_univ s)
  ring

end Ladder
end Charge
end Plaquette
