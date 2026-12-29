module

public import Plaquette.RiserDual
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Transfer twice, bounding the error by summed commutators rather than a volume-squared estimate. -/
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

variable [Nonempty κ] (h : Fast H E K) (hp : Gate H P) (hq : Gate H Q) (hu : Gate H U)
  (hc : ∀ i, E (i,s)*P = Q*E (i,s)) (hd : ∀ i, E (i,s)*Q = U*E (i,s))

include h hq hu hd in
theorem repeat_term (i : ι) :
    ‖observe H Q (front K H E (i,s) * (flow H E K s)ᴴ * (E (i,s))ᴴ)‖ ≤
      count ι * mass H U + mass H Q * ‖kick false (front K H E (i,s)) (flow H E K s)ᴴ‖ := by
  let A := front K H E (i,s)
  let T := (flow H E K s)ᴴ
  let Y := (E (i,s))ᴴ
  have hy : ‖Y‖ ≤ 1 := by rw [show Y = (E (i,s))ᴴ from rfl,Matrix.l2_opNorm_conjTranspose];exact h.norm _
  have hy' : ‖A*Y‖ ≤ 1 :=
    (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) hy).trans (front_one h _))
  change ‖observe H Q (A*T*Y)‖ ≤ _
  have he : A*T*Y = T*(A*Y) + kick false A T*Y := by rw [even_kick];noncomm_ring
  rw [he,map_add]
  refine (norm_add_le ..).trans (add_le_add ((other_side h hq hu hd _).trans
    (mul_le_of_le_one_right (mul_nonneg (count_nn _) (norm_nonneg _)) hy')) ?_)
  exact (hq.cap h.herm _).trans (mul_le_mul_of_nonneg_left
    ((norm_mul_le ..).trans (mul_le_of_le_one_right (norm_nonneg _) hy)) (norm_nonneg _))

include h hp hq hu hc hd in
theorem repeated :
    ‖observe H P ((flow H E K s)ᴴ * flow H E K s)‖ ≤
      count ι ^ 2 * mass H U + mass H Q * (count ι * (2 * ceiling K ^ 3)) := by
  rw [shift_trace h hp hq hc]
  refine (norm_sum_le ..).trans ((sum_le_sum fun i _ => repeat_term h hq hu hd i).trans ?_)
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← Finset.mul_sum]
  exact add_le_add (le_of_eq (by unfold count;ring))
    (mul_le_mul_of_nonneg_left (pass_cost h s) (norm_nonneg _))

end Ladder
end Charge
end Plaquette
