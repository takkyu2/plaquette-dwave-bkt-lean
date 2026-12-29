module

public import Plaquette.Actual
public import Plaquette.Linked
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Summation on the complete graph within one cell. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Crystal
open Tensor Local Plaquette.Lattice Mirror
set_option synthInstance.maxSize 4096


variable {n d M : ℕ}


theorem oriented_sum (F : Fin M → Fin M → ℝ) :
    (∑ k : Pair M, F k.val.1 k.val.2) =
      ∑ i, ∑ j, if i < j then F i j else 0 := by
  let f (k : Fin M × Fin M) := if k.1 < k.2 then F k.1 k.2 else 0
  have h := Fintype.sum_subtype_add_sum_subtype (fun k : Fin M × Fin M => k.1 < k.2) f
  rw [Fintype.sum_prod_type] at h
  have ht (k : Pair M) : f k.val = F k.val.1 k.val.2 := ite_eq_left k.property
  have hu (k : {i : Fin M × Fin M // ¬i.1 < i.2}) : f k.val = 0 := ite_eq_right k.property
  simp only [ht,hu,sum_const_zero,add_zero] at h
  exact h

theorem twice_sum (F : Fin M → Fin M → ℝ) (h : ∀ i j, F i j = F j i) :
    2 * (∑ k : Pair M, F k.val.1 k.val.2) + ∑ i, F i i = ∑ i, ∑ j, F i j := by
  rw [oriented_sum,two_mul]
  conv_lhs => lhs; rhs; rw [sum_comm]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hh (j : Fin M) :
      (if i < j then F i j else 0) + (if j < i then F j i else 0) +
        (if i = j then F i j else 0) = F i j := by
    rcases lt_trichotomy i j with he|he|he
    · simp [he,he.ne,he.not_gt]
    · subst j; simp
    · simp [he,he.ne',he.not_gt,h i j]
  simpa only [sum_add_distrib,sum_ite_eq,mem_univ,ite_true] using
    sum_congr (s₁ := univ) rfl (fun j _ => hh j)

theorem pair_size : (Fintype.card (Pair M) : ℝ) = M*(M-1:ℝ)/2 := by
  have h := twice_sum (fun _ _ : Fin M => 1) (by intros; rfl)
  simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin,mul_one] at h
  linarith only [h]

end Crystal
end Plaquette
