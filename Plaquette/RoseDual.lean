module

public import Plaquette.RoseSymmetry
public import Plaquette.RoseWired
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Kernel symmetries of the two possible real bilinear forms. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Tensor
namespace Rose
set_option synthInstance.maxSize 4096

open Matrix Mirror Filter Topology Grove
open scoped Matrix.Norms.L2Operator

variable {E κ C α : Type} [Fintype κ] [Fintype C] [DecidableEq C]
    [Fintype E] [DecidableEq E] {l : List α} {f : E → Bool → Signal C α}
    {q : ℝ} {u v : Line E} {n : ℕ}

variable {S : Type} [Fintype S]

def plain (x : S → Pair E) (i : S × Bool) := x i.1 i.2
def other (x : S → Pair E) (i : S × Bool) := x i.1 (!i.2)

omit [DecidableEq E]

theorem symmetric (l : List α) (f : E → Bool → Signal C α) (x : S → Pair E) (n : ℕ) :
    (kernel l f (plain x) (other x) n)ᵀ = kernel l f (plain x) (other x) n := by
  rw [kernel,Fintype.sum_prod_type,transpose_sum]
  refine sum_congr rfl fun s _ => ?_
  simp only [Fintype.sum_bool,plain,other,Bool.not_true,Bool.not_false,joint,
    transpose_add,transpose_mul,transpose_transpose,add_comm]

abbrev Alt := Bool × Bool

def fstAlt (x : S → Bool → Pair E) (i : S × Alt) :=
  if i.2.1 then x i.1 true i.2.2 else -x i.1 false i.2.2

def sndAlt (x : S → Bool → Pair E) (i : S × Alt) :=
  x i.1 (!i.2.1) (!i.2.2)

theorem press_neg (l : List α) (f : E → Bool → Signal C α) (u : Line E) (n : ℕ) :
    press l f (-u) n = -press l f u n := by
  simp only [press,Pi.neg_apply,neg_smul,sum_neg_distrib]

theorem alternating (l : List α) (f : E → Bool → Signal C α) (x : S → Bool → Pair E) (n : ℕ) :
    (kernel l f (fstAlt x) (sndAlt x) n)ᵀ = -kernel l f (fstAlt x) (sndAlt x) n := by
  rw [kernel,Fintype.sum_prod_type,transpose_sum,← sum_neg_distrib]
  refine sum_congr rfl fun s _ => ?_
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,fstAlt,sndAlt,
    Bool.not_true,Bool.not_false,ite_true,Bool.false_eq_true,ite_false,
    joint,press_neg,transpose_add,transpose_mul,transpose_transpose,transpose_neg,
    mul_neg]
  abel

end Rose
end Surface
end Plaquette
