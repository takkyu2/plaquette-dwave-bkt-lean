module

public import Plaquette.GroveOverlap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Absolute summation of pair sources at bounded total mass. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crystal
open Surface Mirror Tensor
namespace Canopy
set_option synthInstance.maxSize 4096

variable {n d : ℕ} {B : Type} [Fintype B]


open Grove

variable {α τ I : Type} [Fintype τ] [DecidableEq τ] [Fintype I] [DecidableEq I]
    {H : α → Sq τ} {l : List α} {F : I → Duo τ α}
    {P Z : ℝ}

structure Absolute (H : α → Sq τ) (l : List α) (F : I → Duo τ α) (P Z : ℝ) : Prop where
  cost : 0 ≤ P
  part : 0 < Z
  bound : ∀ s, |moment H l F s| ≤ P ^ s.card * Z

theorem Absolute.raw (hp : Absolute H l F P Z) (w : I → ℂ) :
    ‖series H l F w‖ ≤ Real.exp (∑ i, P * ‖w i‖) * Z := by
  have hv (s : Fock I) : ‖mon (-w) s * (moment H l F s : ℂ)‖ ≤
      (∏ i ∈ s, P * ‖w i‖) * Z := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mon,norm_prod,prod_mul_distrib,prod_const]
    simp only [Pi.neg_apply,norm_neg]
    exact (mul_le_mul_of_nonneg_left (hp.bound s) (prod_nonneg fun _ _ =>
      norm_nonneg _)).trans_eq (by ring)
  refine (norm_sum_le _ _).trans ((sum_le_sum fun s _ => hv s).trans ?_)
  rw [← Finset.sum_mul,Real.exp_sum]
  apply mul_le_mul_of_nonneg_right _ hp.part.le
  have hh : ∀ s : Finset I, ∏ i ∈ s, (1 + P * ‖w i‖) ≤ ∏ i ∈ s, Real.exp (P * ‖w i‖) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [prod_insert hi,prod_insert hi,add_comm]
      exact mul_le_mul (Real.add_one_le_exp _) ih (prod_nonneg fun _ _ =>
        add_nonneg zero_le_one (mul_nonneg hp.cost (norm_nonneg _))) (Real.exp_pos _).le
  specialize hh univ
  rwa [prod_one_add,powerset_univ] at hh

end Canopy
end Crystal
end Plaquette
