module

public import Plaquette.RiserDual
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! In the middle sector the relevant population or vacancy count dominates the smearing error. -/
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

variable [Nonempty κ] (h : Fast H E K) (hp : Gate H P) (hq : Gate H Q)
  (hc : ∀ i, E (i,s)*P = Q*E (i,s))

include h hp hq hc in
theorem lower (ha : count ι/4 ≤ a) (he : Q * (∑ i, E (i,s) * (E (i,s))ᴴ) = (a:ℂ) • Q) :
    count ι/8 * mass H Q ≤ ‖observe H P (flow H E K s)‖ := by
  have hg : observe H P (flow H E K s) =
      ∑ i, observe H Q (front K H E (i,s) * (E (i,s))ᴴ) := by
    simpa only [one_mul,mul_one] using shift_trace h hp hq hc 1
  have hd : ‖observe H P (flow H E K s) - (a:ℂ) * eval H Q‖ ≤ count ι * (mass H Q * (1/8)) := by
    rw [hg,← smul_eq_mul,← map_smul,← he,← obs,map_sum,← sum_sub_distrib]
    refine (norm_sum_le ..).trans (le_trans (b:=∑ _i : ι, mass H Q * (1/8))
      (sum_le_sum fun i _ => ?_) (by simp [count]))
    rw [← map_sub,← sub_mul]
    refine (hq.cap h.herm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine (norm_mul_le ..).trans ?_
    rw [Matrix.l2_opNorm_conjTranspose]
    exact (mul_le_of_le_one_right (norm_nonneg _) (h.norm _)).trans
      (almost h.herm h.nn (h.bound _))
  have hl := (abs_norm_sub_norm_le ..).trans hd
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith [count_nn ι] : 0 ≤ a)] at hl
  unfold mass at *
  linarith only [(abs_le.mp hl).1,mul_le_mul_of_nonneg_right ha (norm_nonneg (eval H Q))]

end Ladder
end Charge
end Plaquette
