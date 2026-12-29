module

public import Plaquette.RiserProj
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Particle and hole populations in the exact Fock-space basis. -/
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

variable [DecidableEq ι]

theorem up (j : ℤ) (i : ι) :
    basic (i,false) * pane ι j = pane ι (j+1) * basic (i,false) :=
  pane_move (k:=1) (by simpa using create_shift order (fun _ => 1) i) j

theorem down (j : ℤ) (i : ι) :
    basic (i,true) * pane ι j = pane ι (j-1) * basic (i,true) := by
  simp only [sub_eq_add_neg,basic,ite_true,real_adjoint]
  exact pane_move (k:= -1) (by simpa using (create_shift order (fun _ => 1) i).transpose) _

theorem population (ι : Type) [Fintype ι] [DecidableEq ι] (j : ℤ) :
    pane ι j * (∑ i : ι, basic (i,false) * (basic (i,false))ᴴ) =
      (↑(j:ℝ):ℂ) • pane ι j := by
  change pane ι j * (∑ i : ι, basic (i,false) * basic (i,true)) = _
  simp only [← as_number,← liftR_sum,Bank.electron,pane,← liftR_mul,← lift_scale]
  apply congrArg liftR
  rw [panel,diagonal_mul_diagonal]
  ext x y
  by_cases he : x=y
  · subst y
    simp only [diagonal_apply_eq,Matrix.smul_apply,smul_eq_mul]
    split
    · rename_i h
      simp [← h]
    simp
  simp [he]

theorem holes (ι : Type) [Fintype ι] [DecidableEq ι] (j : ℤ) :
    pane ι j * (∑ i : ι, basic (i,true) * (basic (i,true))ᴴ) =
      (↑(count ι - j):ℂ) • pane ι j := by
  have he (i : ι) : basic (i,true) * (basic (i,true))ᴴ =
      1 - basic (i,false) * (basic (i,false))ᴴ := by
    apply eq_sub_of_add_eq
    rw [← basic_adjoint,← basic_adjoint]
    simpa only [odd_kick,ite_true,toggle,Equiv.coe_fn_mk,Bool.not_true,Bool.not_false] using cross i i
  simp only [he,sum_sub_distrib,sum_const,card_univ,mul_sub,population,count,Complex.ofReal_sub,
    Complex.ofReal_natCast,sub_smul]
  rw [Matrix.mul_smul,mul_one,Nat.cast_smul_eq_nsmul ℂ]

end Ladder
end Charge
end Plaquette
