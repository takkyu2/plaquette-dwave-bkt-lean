module

public import Plaquette.CrownSite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Operators on a single group. A one-body field has a product exponential and the Lie bracket is exact. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crown
open Filter Topology
variable {t w v u x y r q n γ : ℝ}

open Matrix NormedSpace Tensor
open scoped Matrix.Norms.L2Operator
variable {κ : Type} [Fintype κ] [DecidableEq κ]
  {A C R S Z P Q X Y : Sq κ} {f : Sq κ →ₗ[ℝ] ℝ}

variable {J : Type} [Fintype J] [DecidableEq J] {i j : J}

def total (J : Type) [DecidableEq J] [Fintype J] (A : Sq κ) := ∑ i : J, atLeaf i A

theorem total_tr (J : Type) [DecidableEq J] [Fintype J] (A : Sq κ) :
    (total J A)ᵀ = total J Aᵀ := by simp only [total,transpose_sum,atLeaf_tr]

theorem total_sub (J : Type) [DecidableEq J] [Fintype J] (A B : Sq κ) :
    total J (A-B) = total J A - total J B := by simp [total,sum_sub_distrib]

theorem total_smul (J : Type) [DecidableEq J] [Fintype J] (x : ℝ) (A : Sq κ) :
    total J (x • A) = x • total J A := by simp [total,smul_sum]

theorem single_lie (i : J) (A B : Sq κ) :
    total J A * atLeaf i B - atLeaf i B * total J A = atLeaf i (A*B-B*A) := by
  rw [total,Finset.sum_mul,Finset.mul_sum,← sum_sub_distrib,sum_eq_single_of_mem i (mem_univ _)]
  · rw [map_sub,map_mul,map_mul]
  intro j _ hj
  exact sub_eq_zero.mpr (atLeaf_far hj A B).eq

theorem total_lie (J : Type) [Fintype J] [DecidableEq J] (A B : Sq κ) :
    total J A * total J B - total J B * total J A = total J (A*B-B*A) := by
  rw [show total J B = ∑ i : J, atLeaf i B from rfl,Finset.mul_sum,Finset.sum_mul,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => single_lie _ _ _

open scoped Matrix.Norms.Operator in
theorem exp_post (i : J) (A : Sq κ) : exp (atLeaf i A) = atLeaf i (exp A) :=
  (map_exp (atLeaf i) (atLeaf i (κ:=κ)).toLinearMap.continuous_of_finiteDimensional A).symm

theorem exp_total_part (S : Finset J) (A : Sq κ) :
    exp (∑ i ∈ S, atLeaf i A) = weave (fun i => if i ∈ S then exp A else 1) := by
  induction S using Finset.induction_on with
  | empty => simp [weave_one]
  | @insert i S hi ih =>
    rw [sum_insert hi,Matrix.exp_add_of_commute _ _
      (Commute.sum_right _ _ _ (fun j hj => atLeaf_far (fun h : i = j => hi (h.symm ▸ hj)) A A)),
        exp_post,ih,atLeaf_eq,weave_mul]
    congr 1
    funext j
    by_cases h : i = j
    · subst j;simp [post,hi]
    simp [post,h,Ne.symm h]

theorem exp_total (J : Type) [Fintype J] [DecidableEq J] (A : Sq κ) :
    exp (total J A) = weave (fun _ => exp A) := by
  simp only [total,exp_total_part,mem_univ,ite_true]

theorem trace_total (J : Type) [Fintype J] [DecidableEq J] (A : Sq κ) :
    (exp (total J A)).trace = (exp A).trace ^ Fintype.card J := by
  rw [exp_total,weave_trace,prod_const,card_univ]

theorem weave_step (F : J → Sq κ) (i : J) (A : Sq κ) :
    (weave F * atLeaf i A).trace = (F i * A).trace * ∏ j ∈ univ.erase i, (F j).trace := by
  rw [atLeaf_eq,weave_mul,weave_trace,← mul_prod_erase _ _ (mem_univ i)]
  simp only [post,ite_true]
  congr 1
  exact prod_congr rfl fun j hj => by simp [(mem_erase.mp hj).1.symm]

theorem trace_insert (J : Type) [Fintype J] [DecidableEq J] (A B : Sq κ)
    {a : ℝ} (h : (exp A * B).trace = a * (exp A).trace) :
    (exp (total J A) * total J B).trace =
       (Fintype.card J*a)*(exp (total J A)).trace := by
  rw [exp_total,total,Finset.mul_sum,trace_sum]
  have hh (i : J) : (weave (fun _ => exp A) * atLeaf i B).trace =
      a*(weave (fun _ : J => exp A)).trace := by
    rw [weave_step,h,weave_trace,mul_assoc,mul_prod_erase _ (fun _ : J => (exp A).trace) (mem_univ i)]
  simp only [hh,sum_const,card_univ,nsmul_eq_mul,mul_assoc]

end Crown
end Plaquette
