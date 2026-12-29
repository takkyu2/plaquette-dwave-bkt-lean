module

public import Plaquette.RoseSpin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Operator obtained by replacing an alternating combination by a scalar product. -/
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

def fstDot (x : S → Bool → Pair E) (i : S × Alt) := x i.1 i.2.1 i.2.2
def sndDot (x : S → Bool → Pair E) (i : S × Alt) := x i.1 (!i.2.1) i.2.2

omit [DecidableEq E]

theorem dot_symm (l : List α) (f : E → Bool → Signal C α) (x : S → Bool → Pair E) (n : ℕ) :
    (kernel l f (fstDot x) (sndDot x) n)ᵀ = kernel l f (fstDot x) (sndDot x) n := by
  rw [kernel,Fintype.sum_prod_type,transpose_sum]
  refine sum_congr rfl fun s _ => ?_
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,fstDot,sndDot,Bool.not_true,
    Bool.not_false,joint,transpose_add,transpose_mul,transpose_transpose]
  abel

theorem spinning (l : List α) (f : E → Bool → Signal C α) (x : S → Bool → Pair E)
    (n : ℕ) (W : Paths C (subdivide n l) → ℝ)
    (h : ∀ s e, Spin W (joint l f (x s false (!e)) (x s true e) n)
      (joint l f (x s false e) (x s true e) n)) :
    Spin W (kernel l f (fstAlt x) (sndAlt x) n) (-kernel l f (fstDot x) (sndDot x) n) := by
  rw [kernel,kernel,Fintype.sum_prod_type,Fintype.sum_prod_type (f:=fun i =>
    joint l f (fstDot x i) (sndDot x i) n),← sum_neg_distrib]
  apply Spin.sum
  intro s
  have he := Spin.sum (fun e => (h s e).pair)
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,fstAlt,sndAlt,fstDot,sndDot,
    Bool.not_true,Bool.not_false,ite_true,Bool.false_eq_true,ite_false,joint,
    press_neg,mul_neg,transpose_mul,transpose_transpose] at he ⊢
  convert he using 1 <;> abel

end Rose
end Surface
end Plaquette
