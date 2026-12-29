module

public import Plaquette.MolCellVoltage
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Complete graph of a molecular cell. Each edge is counted in increasing Fock mode order. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Tensor Matrix

namespace Cellar
open Crown
variable {J : Type} [Fintype J]
abbrev Edge (J : Type) [Fintype J] := {z : Tag J × Tag J // order z.1 < order z.2}

namespace Intra
abbrev left (i : Edge J) := i.val.1
abbrev right (i : Edge J) := i.val.2

theorem distinct (i : Edge J) : left i ≠ right i :=
  fun e => i.property.ne (congrArg order e)

theorem miss {e f : Edge J} (h : e ≠ f) :
    (left e ≠ left f ∧ left e ≠ right f) ∨ (right e ≠ left f ∧ right e ≠ right f) := by
  by_contra! g
  have he : order (left e) < order (right e) := e.property
  have hf : order (left f) < order (right f) := f.property
  by_cases x : left e = left f
  · have k : right e ≠ left f := by rw [← x];exact (distinct e).symm
    exact h (Subtype.ext (Prod.ext x (g.2 k)))
  have y := g.1 x
  have k : right e ≠ right f := by rw [← y];exact (distinct e).symm
  have b := not_not.mp (mt g.2 k)
  rw [y,b] at he
  exact he.not_ge hf.le

theorem same {e f : Edge J} (a : left e = left f ∨ left e = right f)
    (b : right e = left f ∨ right e = right f) : e = f := by
  by_contra n
  rcases miss n with u|v
  · exact a.elim u.1 u.2
  · exact b.elim v.1 v.2

variable {A : Type} [AddCommMonoid A]

theorem oriented_sum (F : Tag J → Tag J → A) :
    (∑ k : Edge J, F (left k) (right k)) =
      ∑ i, ∑ j, if order i < order j then F i j else 0 := by
  let f (k : Tag J × Tag J) := if order k.1 < order k.2 then F k.1 k.2 else 0
  have h := Fintype.sum_subtype_add_sum_subtype
    (fun k : Tag J × Tag J => order k.1 < order k.2) f
  rw [Fintype.sum_prod_type] at h
  have ht (k : Edge J) : f k.val = F (left k) (right k) := ite_eq_left k.property
  have hu (k : {i : Tag J × Tag J // ¬order i.1 < order i.2}) : f k.val = 0 :=
    ite_eq_right k.property
  simp only [ht,hu,sum_const_zero,add_zero] at h
  exact h

theorem twice_sum (F : Tag J → Tag J → A) (h : ∀ i j, F i j = F j i) :
    (∑ k : Edge J, F (left k) (right k)) + (∑ k : Edge J, F (left k) (right k)) +
    ∑ i, F i i = ∑ i, ∑ j, F i j := by
  classical
  rw [oriented_sum]
  conv_lhs => lhs; rhs; rw [sum_comm]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hh (j : Tag J) :
      (if order i < order j then F i j else 0) + (if order j < order i then F j i else 0) +
        (if i = j then F i j else 0) = F i j := by
    rcases lt_trichotomy (order i) (order j) with he|he|he
    · have e : i ≠ j := fun g => he.ne (congrArg order g)
      simp [he,e,he.not_gt]
    · obtain rfl := order_injective he
      simp
    · have e : i ≠ j := fun g => he.ne' (congrArg order g)
      simp [he,e,he.not_gt,h i j]
  simpa only [sum_add_distrib,sum_ite_eq,mem_univ,ite_true] using
    sum_congr (s₁ := univ) rfl (fun j _ => hh j)
end Intra

def population (J : Type) [Fintype J] := 2*pop J

theorem population_eq (J : Type) [Fintype J] : (Fintype.card (Tag J):ℝ) = population J := by
  simp [population,pop,Tag]

theorem population_min (J : Type) [Fintype J] [Nonempty J] : 2 ≤ population J := by
  unfold population
  linarith only [pop_one J]

end Cellar

end Mol
end Plaquette
