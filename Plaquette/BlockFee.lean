module

public import Plaquette.GasDelete
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A positive supersolution for a finite system of deletion inequalities. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Polymer
open scoped Classical

variable {α : Type} {G : Contact α} {A B D E U V : Finset α} {x y : α}
variable {d : α → ℝ} {w : α → ℂ}

structure Sparse (G : Contact α) (d : α → ℝ) (D : Finset α) : Prop where
  nonneg : ∀ x ∈ D, 0 ≤ d x
  small : ∀ x ∈ D, ∑ y ∈ hood G D x, d y ≤ 1/16

def fee (d : α → ℝ) (A : Finset α) := Real.exp (4*∑ x ∈ A, d x)

theorem fee_pos (d : α → ℝ) (A : Finset α) : 0 < fee d A := Real.exp_pos _

@[simp] theorem fee_empty (d : α → ℝ) : fee d ∅ = 1 := by simp [fee]

theorem Sparse.restrict (h : Sparse G d D) (ha : A ⊆ D) : Sparse G d A := by
  refine ⟨fun x hx => h.nonneg x (ha hx),fun x hx => ?_⟩
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ ha)
    (fun y hy _ => h.nonneg y (mem_hood.mp hy).1)).trans (h.small x (ha hx))

theorem Sparse.point (h : Sparse G d D) (hx : x ∈ D) : d x ≤ 1/16 :=
  (single_le_sum (f:=d) (fun y hy => h.nonneg y (mem_hood.mp hy).1)
    (mem_hood.mpr ⟨hx,G.self x⟩)).trans (h.small x hx)

theorem Sparse.near (h : Sparse G d D) (hx : x ∈ D) : fee d (hood G D x) ≤ 2 := by
  refine (Real.exp_le_exp.mpr (by linarith [h.small x hx] :
    4*∑ y ∈ hood G D x, d y ≤ 1/2)).trans ?_
  exact (Real.exp_bound_div_one_sub_of_interval (x:=1/2) (by norm_num) (by norm_num)).trans
    (by norm_num)

variable [DecidableEq α]

theorem Sparse.union (h : Sparse G d D) (ha : A ⊆ D) (B : Finset α) :
    fee d (A ∪ B) ≤ fee d A * fee d B := by
  unfold fee
  rw [← Real.exp_add,← mul_add]
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun x hx => h.nonneg x (ha (mem_inter.mp hx).1))

theorem Sparse.neighbors (h : Sparse G d D) (ha : A ⊆ D) (hx : x ∈ D) :
    fee d (A∪hood G D x) ≤ fee d A*2 :=
  (h.union ha _).trans (mul_le_mul_of_nonneg_left (h.near hx) (fee_pos ..).le)

theorem Sparse.erase (h : Sparse G d D) (ha : A ⊆ D) (hx : x ∈ A) :
    fee d (A.erase x) + d x * fee d (A∪hood G D x) ≤ fee d A := by
  have hp := h.nonneg x (ha hx)
  have hu := h.point (ha hx)
  have he : fee d (A.erase x) ≤ (1-2*d x)*fee d A := by
    have hi : 1 ≤ (1-2*d x)*Real.exp (4*d x) := by
      nlinarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (4*d x))
        (show 0 ≤ 1-2*d x by linarith),mul_le_mul_of_nonneg_left hu hp,hp]
    have he : fee d A = Real.exp (4*d x) * fee d (A.erase x) := by
      rw [fee,fee,← Real.exp_add,← mul_add,add_sum_erase _ _ hx]
    rw [he,← mul_assoc]
    exact le_mul_of_one_le_left (fee_pos ..).le hi
  linarith only [he,mul_le_mul_of_nonneg_left (h.neighbors ha (ha hx)) hp]

end Polymer
end Plaquette
