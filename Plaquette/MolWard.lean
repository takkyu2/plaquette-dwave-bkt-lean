module

public import Plaquette.MolTight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Balance of creation and annihilation in the presence of the staggered part. Each group still admits independent permutations. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Crown
namespace Twins
open Matrix NormedSpace Tensor Filter Topology Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
variable {t w v u x y r n γ : ℝ}
  {J : Type} [Fintype J] [DecidableEq J] {i j : J}

variable {q : Mix} {κ : Type} [Fintype κ] [DecidableEq κ]
  {μ : Sq κ →ₗ[ℝ] ℝ} {a b c d ε : ℝ}
  {K X Y B U V : Double J} {s z : ℝ} {l p : ℕ}
  {F G : Finset (Tag J)} {k : ℤ}

theorem permute (e : Shuffle J) (t : ℝ) (q : Mix) (γ : ℝ) :
    relabel e (oven J t q γ) = oven J t q γ := by
  simp only [oven,relabel_engine,map_add,map_sub,map_mul,map_smul,relabel_tr,
    liftDiff,axDiff,square,relabel_group]

open scoped Matrix.Norms.Operator in
theorem wait_fixed (D : Finset (Tag J)) (t : ℝ) (q : Mix) (γ s : ℝ) :
    Fixed D (waitFor (oven J t q γ) s) := by
  intro e _
  have hc : Continuous (relabel e) := (relabel e).toLinearMap.continuous_of_finiteDimensional
  have hh := map_exp (relabel e) hc (s • oven J t q γ)
  rw [map_smul,permute] at hh
  exact hh

theorem fixed_run (h : Run (oven J t q γ) r γ l s X F k a) : Fixed F X := by
  induction h with
  | start => exact .one _
  | free _ ht ih => exact ih.mul (wait_fixed _ _ _ _ _)
  | mark _ hi _ ih => exact (ih.weaken (subset_insert ..)).mul (.tagged (mem_insert_self ..) _)

variable (J) [Nonempty J]
theorem invariant (t : ℝ) (q : Mix) (γ : ℝ) : Commute (oven J t q γ) (balanceAxis J) := by
  have a : lie (balanceAxis J) (liftDiff J) = liftDiff J := by
    rw [liftDiff,lie_sub,balance_lie,balance_lie,axial_up]
  have b : lie (balanceAxis J) (liftDiff J)ᵀ = -(liftDiff J)ᵀ := by
    rw [liftDiff,transpose_sub,group_tr,group_tr,up_tr,lie_sub,balance_lie,balance_lie,
      lie_flip axial down,show lie down axial = down from down_bracket]
    simp [group,mean,total,Finset.sum_neg_distrib,sub_eq_add_neg,add_comm]
  have c : lie (balanceAxis J) (axDiff J) = 0 := by
    rw [axDiff,lie_sub,balance_axis,balance_axis,sub_zero]
  have d : (axDiff J)ᵀ = axDiff J := by rw [axDiff,transpose_sub,group_tr,group_tr,axial_tr]
  have z := lie_eq_zero (conservation J t (t*q.v) γ).symm
  apply Commute.symm
  apply sub_eq_zero.mp
  change lie _ _ = 0
  simp only [oven,square,transpose_transpose,lie_add,lie_smul,lie_sub,z,lie_mul,a,b,d,c,
    mul_neg,neg_mul,mul_zero,zero_mul,add_neg_cancel,neg_add_cancel,zero_add,
    sub_zero,smul_zero]

theorem charge (t : ℝ) (q : Mix) (γ : ℝ) (d : Bool) (l : ℕ) :
    measure J t q γ (key J d ^ l) = if (l:ℤ)*degree d = 0 then 1 else 0 := by
  by_cases hl : (l:ℤ)*degree d = 0
  · rw [ite_eq_left hl]
    have h : l = 0 := by cases d <;> simpa [degree] using hl
    rw [h,pow_zero,(legal ..).one]
  rw [ite_eq_right hl]
  have ht : (l:ℝ)*(degree d:ℝ) ≠ 0 := by exact_mod_cast hl
  have hh := ward (invariant J t q γ) (key J d ^ l)
  rw [key,charge_pow (balance_ladder J false d),map_smul,smul_eq_mul] at hh
  exact (mul_eq_zero.mp hh).resolve_left ht

end Twins
end Crown
end Plaquette
