module

public import Plaquette.CutGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! Grid differences, the Dirichlet form with each bond counted once, and its kernel. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Crystal

set_option synthInstance.maxSize 4096


variable {n d : ℕ}


variable {X : Type} [DecidableEq X]

def atomAt (x y : X) : ℝ := if x = y then 1 else 0

def bondAt (f h : X → ℝ) (x y : X) := (f x - f y)*(h x - h y)

omit [DecidableEq X] in
theorem bond_rev (f h : X → ℝ) (x y : X) : bondAt f h x y = bondAt f h y x := by
  unfold bondAt; ring

def dir (f h : Grid n d → ℝ) := ∑ a, ∑ x, bondAt f h x (step a x)

def lap (f : Grid n d → ℝ) (x : Grid n d) := dir f (atomAt x)

theorem lap_apply (f h : Grid n d → ℝ) :
    ∑ x, lap f x * h x = dir f h := by
  simp only [lap,dir,Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp only [bondAt,atomAt,mul_assoc,← Finset.mul_sum,sub_mul,sum_sub_distrib,ite_mul,
    one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]

theorem dir_symm (f h : Grid n d → ℝ) : dir f h = dir h f := by
  unfold dir
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

theorem dir_single (x : Grid n d) (f : Grid n d → ℝ) :
    ∑ y, lap (atomAt x) y * f y = lap f x := by rw [lap_apply,dir_symm,lap]

theorem lap_sum (f : Grid n d → ℝ) : ∑ x, lap f x = 0 := by
  simpa [dir,bondAt] using lap_apply f (fun _ => 1)

omit [DecidableEq X] in
theorem bond_nonneg (f : X → ℝ) (x y : X) : 0 ≤ bondAt f f x y := mul_self_nonneg _

theorem dir_nonneg (f : Grid n d → ℝ) : 0 ≤ dir f f :=
  sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => bond_nonneg _ _ _))

theorem fixed_axis {f : Grid n d → ℝ} {a : Fin n} (hf : ∀ x, f (step a x) = f x)
    (t : Slice a d) (u v : Cycle d) :
    f (cell a u t) = f (cell a v t) := by
  have he (k : ℕ) : f (cell a (u+k) t) = f (cell a u t) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ,← add_assoc,← along,hf,ih]
  simpa using (he (v-u).val).symm

theorem fixed_dirs (f : Grid n d → ℝ) (hf : ∀ a x, f (step a x) = f x)
    (x y : Grid n d) : f x = f y := by
  let z (s : Finset (Fin n)) (i : Fin n) := if i ∈ s then y i else x i
  have he (s : Finset (Fin n)) : f x = f (z s) := by
    induction s using Finset.induction with
    | empty => simp [z]
    | @insert a s ha ih =>
      let t : Slice a d := fun j => z s j.val
      have hc (r : Finset (Fin n)) (ht : ∀ i, i ≠ a → z r i = z s i) :
          z r = cell a (z r a) t := by
        funext i
        by_cases hi : i = a
        · subst i; rw [cell_ax]
        · rw [cell_idx _ _ _ hi,ht _ hi]
      exact ih.trans ((congrArg f (hc s (fun _ _ => rfl))).trans
        ((fixed_axis (hf a) t _ _).trans (congrArg f (hc (insert a s)
          (fun i hi => by simp [z,hi]))).symm))
  simpa [z] using he univ

theorem dir_null (f : Grid n d → ℝ) (he : dir f f = 0) (x y : Grid n d) : f x = f y := by
  apply fixed_dirs f _ x y
  intro a z
  have ha := (sum_eq_zero_iff_of_nonneg (fun _ _ => sum_nonneg
    (fun _ _ => bond_nonneg _ _ _))).mp he a (mem_univ _)
  have hz := (sum_eq_zero_iff_of_nonneg (fun _ _ => bond_nonneg _ _ _)).mp ha z (mem_univ _)
  rw [bondAt,mul_eq_zero,or_self,sub_eq_zero] at hz
  exact hz.symm


end Crystal
end Plaquette
