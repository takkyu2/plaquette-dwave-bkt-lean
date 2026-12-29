module

public import Plaquette.BellShare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A sharp simultaneous bound at a site of any degree. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


variable {κ : Type} [Fintype κ] [DecidableEq κ]

variable {α : Type} [Fintype α] [DecidableEq α] {μ : Sq κ →ₗ[ℝ] ℝ} (hk : Law μ)
include hk

theorem star_bound (A : α → Sq κ) (ha : ∀ i, (A i)ᵀ = A i)
    (hs : ∀ i, A i * A i = (2:ℝ) • A i)
    (hh : ∀ i j, i ≠ j → 2 * μ (A i * A j) ≤ μ (A i) + μ (A j)) :
    (∑ i, μ (A i)) ≤ (Fintype.card α:ℝ) + 1 := by
  have ht (i j : α) :
      2 * μ (A i * A j) ≤ μ (A i) + μ (A j) + (if i=j then 2*μ (A i) else 0) := by
    by_cases h : i = j
    · subst j; rw [ite_eq_left rfl,hs,map_smul,smul_eq_mul]; exact le_of_eq (by ring)
    · rw [ite_eq_right h,add_zero]; exact hh i j h
  have he := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => ht i j
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,← Finset.mul_sum,
    sum_ite_eq,mem_univ,ite_true] at he
  have hu := hk.cauchy_sq 1 (∑ i, A i)
  rw [transpose_one,one_mul,one_mul,hk.one,one_mul,transpose_sum] at hu
  simp only [ha,Matrix.sum_mul,Matrix.mul_sum,map_sum] at hu
  rw [sum_comm] at hu
  by_contra! hn
  have hp := mul_lt_mul_of_pos_right hn (show 0 < ∑ i, μ (A i) by
    linarith only [hn,Nat.cast_nonneg (α := ℝ) (Fintype.card α)])
  linarith only [he,hu,hp]

theorem bell_star {I E : Type} [DecidableEq I] [Fintype E] (G : Net κ I E)
    (i : I) (j : α → I) (h : Function.Injective j) (hne : ∀ a, i ≠ j a) :
    (∑ a, μ (bell (G.site i) (G.site (j a)))) ≤ (Fintype.card α:ℝ) + 1 :=
  star_bound hk _ (fun a => bell_tr (G.outside (hne a))) (fun a => bell_sq (G.outside (hne a)))
    (fun a b hab => bell_share hk (G.outside (hne a)) (G.outside (hne b)) (G.outside (h.ne hab)))

end Lattice
end Plaquette
