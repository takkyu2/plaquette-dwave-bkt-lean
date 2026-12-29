module

public import Plaquette.AlcoveToll
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Principal blocks in the doubled real representation. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

open Matrix Tensor NormedSpace Bank
namespace Alcove
open scoped Matrix.Norms.Operator
variable {ι : Type} [DecidableEq ι] [Fintype ι] {k : ℕ}
    {K X Y : Sq (Full ι × Bool)}

def floorP (ι : Type) [DecidableEq ι] (k : ℕ) : Sq (Full ι × Bool) :=
  diagonal fun i => if count i.1 = k then 1 else 0

def enter (i : At ι k × Bool) : Full ι × Bool := (put i.1,i.2)
def cut (k : ℕ) (X : Sq (Full ι × Bool)) : Sq (At ι k × Bool) := X.submatrix enter enter

omit [Fintype ι] in
theorem inject : Function.Injective (enter (ι:=ι) (k:=k)) := fun _ _ h =>
  Prod.ext (put_inj (congrArg Prod.fst h)) (congrArg (fun i : Full ι × Bool => i.2) h)

omit [Fintype ι] in
theorem chosen (i : At ι k × Bool) : count (enter i).1 = k := put_count i.1

theorem select (k : ℕ) (f : Full ι × Bool → ℝ) (h : ∀ i, count i.1 ≠ k → f i = 0) :
    ∑ i, f i = ∑ i : At ι k × Bool, f (enter i) := by
  rw [← sum_filter_of_ne (p:=fun i => count i.1 = k) (fun i _ hi =>
    not_ne_iff.mp (fun hn => hi (h i hn)))]
  symm
  exact sum_bij (fun i _ => enter i)
    (fun i _ => mem_filter.mpr ⟨mem_univ _,chosen i⟩)
    (fun _ _ _ _ hi => inject hi) (fun i hi =>
    ⟨(⟨i.1.val,Or.inr (congrArg some (mem_filter.mp hi).2.symm)⟩,i.2),mem_univ _,rfl⟩)
    (fun _ _ => rfl)

theorem cut_trace (k : ℕ) (X : Sq (Full ι × Bool)) :
    (X * floorP ι k).trace = (cut k X).trace := by
  rw [trace,select k]
  · simp [floorP,cut,mul_diagonal,chosen,trace]
  intro i hi
  simp [floorP,mul_diagonal,hi]

theorem cut_mul (h : Commute (floorP ι k) X) (Y : Sq (Full ι × Bool)) :
    cut k (X*Y) = cut k X * cut k Y := by
  ext i j
  rw [cut,submatrix_apply,Matrix.mul_apply,Matrix.mul_apply]
  apply select
  intro l hl
  have he := congrFun (congrFun h.eq (enter i)) l
  simp [floorP,diagonal_mul,mul_diagonal,hl,chosen] at he
  rw [he,zero_mul]

end Alcove
end Plaquette
