module

public import Plaquette.MolTurn
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Sum the four orientation blocks before dropping the diagonal labels. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Tensor Matrix

namespace Cellar
open Crown
open Crown.Twins (Mix oven oven_sym)
variable {J : Type} [Fintype J] [DecidableEq J]


open Plaquette.Cellar (tag_sum)

variable (J)
omit [DecidableEq J] in
theorem sum_const_tag {A : Type} [AddCommMonoid A] [Module ℝ A] (X : A) :
    ∑ _i : Tag J, X = population J • X := by
  rw [sum_const,card_univ,← population_eq,Nat.cast_smul_eq_nsmul]

variable [Nonempty J]
theorem axial_sum :
    ∑ i : Tag J, tag i axial = pop J • (group J false axial + group J true axial) := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool,tag_sum,tag_sum,add_comm,smul_add]

def fourBlock (a b : Bool) (t : ℝ) (q : Mix) :=
  (factorX (orient a b) t q/2) •
    (group J a up * group J b down + group J a down * group J b up) -
  factorZ (orient a b) t q • (group J a axial * group J b axial)

theorem block_sum (a b : Bool) (t : ℝ) (q : Mix) :
    (∑ i : J, ∑ j : J, bare (a,i) (b,j) t q) = pop J ^ 2 • fourBlock J a b t q := by
  simp only [bare,sum_sub_distrib,sum_add_distrib,← Finset.smul_sum,← Finset.mul_sum,
    ← Finset.sum_mul,tag_sum,fourBlock,Matrix.smul_mul,Matrix.mul_smul]
  module

theorem bare_sum (t : ℝ) (q : Mix) :
    ∑ i : Tag J, ∑ j, bare i j t q =
    pop J^2 • (fourBlock J true true t q + fourBlock J true false t q +
      (fourBlock J false true t q + fourBlock J false false t q)) := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,sum_add_distrib,block_sum,smul_add]
  abel

omit [Nonempty J] in
theorem group_move (A B : Sq Bool) :
    group J true A * group J false B = group J false B * group J true A :=
  (wing_comm ..).symm.eq

theorem bare_oven (t : ℝ) (q : Mix) (γ : ℝ) :
    ∑ i : Tag J, ∑ j, bare i j t q =
      (2*population J) • (oven J t q γ - (t*(1+q.v)*γ) • (∑ i : Tag J, tag i axial) +
        (pop J * (t*(1+q.v)*γ^2)) • (1:Double J)) := by
  rw [bare_sum,axial_sum]
  simp only [fourBlock,factorX,factorZ,orient,Bool.xor_false,Bool.xor_true,Bool.not_false,
    Bool.not_true,Bool.false_eq_true,ite_true,ite_false,oven,engine,Crown.cross,
    square,liftDiff,axDiff,transpose_sub,group_tr,up_tr,down_tr,
    axial_tr,sub_mul,mul_sub,group_move,population]
  module

omit [Nonempty J] in
theorem scale_oven (t : ℝ) (q : Mix) (γ b : ℝ) :
    b • oven J t q γ = oven J (b*t) q γ := by
  unfold oven engine Crown.cross
  module

end Cellar

end Mol
end Plaquette
