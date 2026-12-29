module

public import Plaquette.CloudPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module

/-! The two-point spin products are exactly those in the original electronic state. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Stellar

open Matrix Tensor Plaquette.Cellar Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
variable {κ I J : Type} [Fintype κ] [DecidableEq κ] [Fintype I] [DecidableEq I]
  [Fintype J] [Nonempty J]

open Crown
variable {M : Pin → Spot κ} (h : Distinct M) (μ : Sq κ →ₗ[ℝ] ℝ)
  {i j : Pin}

def lateral (R S : Spot κ) :=
  R.op up * S.op down + R.op down * S.op up
def long (R S : Spot κ) := R.op axial * S.op axial
def choose (a b : Bool) : ℝ := if a = b then 1 else 0

theorem label_up (M : Spot κ) : applied M (choose true) (!·) = M.op up := by
  simp [applied,choose,entry,up,down,transpose_single]

theorem label_down (M : Spot κ) : applied M (choose false) (!·) = M.op down := by
  simp [applied,choose,entry,down]

theorem label_height (M : Spot κ) : applied M poleBit id = M.op axial := by
  have e : axial = (1/2:ℝ) • single true true (1:ℝ) - (1/2:ℝ) • single false false (1:ℝ) := by
    ext a b
    cases a <;> cases b <;> norm_num [axial,poleBit,single_apply,diagonal_apply]
  simp only [applied,e,map_sub,map_smul,entry,poleBit,Fintype.sum_bool,id,ite_true,
    Bool.false_eq_true,ite_false]
  module

include h
theorem read_hop (e : i ≠ j) :
    hop (marginal M μ) i j = μ (lateral (M i) (M j)) := by
  rw [lateral,← label_up,← label_down,← label_up,← label_down,← pair_sum h e,
      ← pair_sum h e,← sum_add_distrib,map_sum,hop]
  apply sum_congr rfl
  intro x _
  by_cases t : x i = x j
  · cases u : x j <;> simp [move,choose,t,u]
  have eq : switched x i j = fun k => target i j (!·) (!·) k (x k) := by
    funext k
    by_cases m : k = i
    · subst k
      simp [switched,target]
      cases f : x i <;> cases q : x j <;> simp_all
    by_cases r : k = j
    · subst k
      simp [switched,target,m]
      cases f : x i <;> cases q : x j <;> simp_all
    simp [switched,target,m,r]
  rw [move,ite_eq_right t,eq]
  cases a : x i <;> cases b : x j <;> simp_all [choose,marginal]

theorem read_zz (e : i ≠ j) :
    (∑ x, poleBit (x i) * poleBit (x j) * marginal M μ x x) =
      μ (long (M i) (M j)) := by
  rw [long,← label_height,← label_height,← pair_sum h e,map_sum]
  apply sum_congr rfl
  intro x _
  have ht : (fun k => target i j id id k (x k)) = x := by
    funext k; simp [target]
  rw [map_smul,smul_eq_mul,ht]; rfl

end Stellar
end Plaquette
