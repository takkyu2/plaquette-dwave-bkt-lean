module

public import Plaquette.RushPair
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Off-axis decay for the Gibbs partition function and the d-wave pair insertion. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Charge
open Matrix NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {ι κ J : Type} [Fintype κ] [DecidableEq κ]
  {A B C D X Y W H : CM κ} {K R a b t u v : ℝ} {s : Bool} {z : ℂ}

variable [Fintype ι] [DecidableEq ι] [Fintype J] {P I E : Type} [Fintype P] [DecidableEq P]
  {n : ℕ} {f g : J → ι}

variable [Fintype I] [Fintype E] (c : Cell P I E) (β : ℝ) (w : Bond n → ℝ)

def factorT := 64 * ceiling (rate c β)^4

omit [DecidableEq P] in
theorem factorT_pos : 0 < factorT c β := by
  have : 0 < ceiling (rate c β) := lt_of_lt_of_le (by norm_num) (costs _).1
  unfold factorT
  positivity

theorem field_tail (ht : |t| ≤ Real.pi) (X : CM (Fock (Mode n P))) :
    count (Mode n P) * t^2 * ‖observe (field c β w) (tag _ t) X‖ ≤
      factorT c β * massT (field c β w) * (‖X‖ + variation basic false X) := by
  cases isEmpty_or_nonempty (Mode n P)
  · have := var_nn basic false X
    have hr := factorT_pos c β
    have hm : 0 ≤ massT (field c β w) := norm_nonneg _
    rw [count,Fintype.card_eq_zero,Nat.cast_zero,zero_mul,zero_mul]
    positivity
  exact ((field_fast c β w).tail (tag_twist c β w t) (tag_charged t) ht X).trans_eq
    (by unfold factorT;ring)

theorem plain (ht : |t| ≤ Real.pi) :
    count (Mode n P) * t^2 * ‖eval (field c β w) (tag _ t)‖ ≤
      factorT c β * massT (field c β w) := by
  simpa [obs,variation] using field_tail c β w ht 1

theorem source (ht : |t| ≤ Real.pi) (u v : Fin 4 → P) (x y : Site n) :
    count (Mode n P) * t^2 *
      ‖observe (field c β w) (tag _ t) (liftR (observable u v x y))‖ ≤
      5 * factorT c β * massT (field c β w) := by
  refine (field_tail c β w ht _).trans ?_
  rw [mul_assoc 5,mul_comm 5]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (factorT_pos ..).le (norm_nonneg _))
  exact (add_le_add (pay_obs u v x y).1 (pay_obs u v x y).2).trans_eq (by norm_num)


end Charge
end Plaquette
