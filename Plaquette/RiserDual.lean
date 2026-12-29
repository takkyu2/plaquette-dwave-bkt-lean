module

public import Plaquette.RiserCost
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The second transfer is applied on the opposite side of the inserted generators. -/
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
include h hp hq hc

theorem one_bound (X : CM κ) :
    ‖observe H P (X * flow H E K s)‖ ≤ count ι * mass H Q * ‖X‖ := by
  rw [shift_trace h hp hq hc,mul_assoc]
  refine (norm_sum_le ..).trans (le_trans (b:=∑ _i : ι, mass H Q * ‖X‖)
    (sum_le_sum fun i _ => ?_) (by simp [count]))
  refine (hq.cap h.herm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  refine (norm_mul_le ..).trans ?_
  rw [Matrix.l2_opNorm_conjTranspose]
  refine (mul_le_of_le_one_right (norm_nonneg _) (h.norm _)).trans ?_
  exact (norm_mul_le ..).trans (mul_le_of_le_one_left (norm_nonneg _) (front_one h _))

theorem other_side (X : CM κ) :
    ‖observe H P ((flow H E K s)ᴴ * X)‖ ≤ count ι * mass H Q * ‖X‖ := by
  have he := one_bound h hp hq hc Xᴴ
  rw [Matrix.l2_opNorm_conjTranspose,← norm_star (observe H P (Xᴴ * flow H E K s)),← hp.flip h.herm,conjTranspose_mul,
    conjTranspose_conjTranspose] at he
  exact he

end Ladder
end Charge
end Plaquette
