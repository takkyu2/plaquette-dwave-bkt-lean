module

public import Plaquette.RushDual
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Elementary variation estimates for sums, adjoints, and products. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Charge
open Matrix NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {ι κ J : Type} [Fintype κ] [DecidableEq κ]
  {A B C D X Y W H : CM κ} {K R a b t u v : ℝ} {s : Bool} {z : ℂ}

variable [Fintype J] {E : J → CM κ}
theorem var_nn (E : J → CM κ) (s : Bool) (X : CM κ) : 0 ≤ variation E s X :=
  sum_nonneg fun _ _ => norm_nonneg _

omit [DecidableEq κ] in
theorem kick_add (s : Bool) (X A B : CM κ) :
    kick s X (A+B) = kick s X A + kick s X B := by
  cases s <;> simp [mul_add,add_mul] <;> abel

theorem var_add (E : J → CM κ) (s : Bool) (X Y : CM κ) :
    variation E s (X+Y) ≤ variation E s X + variation E s Y := by
  simp only [variation,kick_add,← Finset.sum_add_distrib]
  exact sum_le_sum fun _ _ => norm_add_le ..

theorem var_scale (E : J → CM κ) (s : Bool) (z : ℂ) (X : CM κ) :
    variation E s (z • X) = ‖z‖ * variation E s X := by
  rw [variation,variation,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [kick_flip,kick_scale,norm_smul,kick_flip]

theorem var_sub (E : J → CM κ) (s : Bool) (X Y : CM κ) :
    variation E s (X-Y) ≤ variation E s X + variation E s Y := by
  simpa only [neg_smul,one_smul,norm_neg,norm_one,one_mul,sub_eq_add_neg] using
    (var_add E s X ((-1:ℂ) • Y)).trans_eq (by rw [var_scale,norm_neg,norm_one,one_mul])

theorem var_sum (E : J → CM κ) (s : Bool) (S : Finset ι) (f : ι → CM κ) :
    variation E s (∑ i ∈ S, f i) ≤ ∑ i ∈ S, variation E s (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => cases s <;> simp [variation]
  | @insert i S hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (var_add ..).trans (add_le_add le_rfl ih)

theorem var_mul (E : J → CM κ) (s r : Bool) (X Y : CM κ) :
    variation E (s ^^ r) (X*Y) ≤ variation E s X * ‖Y‖ + ‖X‖ * variation E r Y := by
  rw [variation,variation,variation,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hl := norm_mul_le (kick s (E i) X) Y
  have hr := norm_mul_le X (kick r (E i) Y)
  cases s
  · rw [show kick (false ^^ r) (E i) (X*Y) =
        kick false (E i) X * Y + X * kick r (E i) Y by
        cases r <;> simp <;> noncomm_ring]
    exact (norm_add_le ..).trans (add_le_add hl hr)
  rw [show kick (true ^^ r) (E i) (X*Y) =
        kick true (E i) X * Y - X * kick r (E i) Y by
        cases r <;> simp <;> noncomm_ring]
  exact (norm_sub_le ..).trans (add_le_add hl hr)

end Charge
end Plaquette
