module

public import Plaquette.LawJoin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Unconstrained selections provide a law without a smallness assumption. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Polymer
open scoped Classical

variable {α : Type} {G : Contact α} {A B D E U V : Finset α} {x y : α}

variable [DecidableEq α] {d : α → ℝ}

def flat (d : α → ℝ) (A : Finset α) := ∏ x ∈ A, d x
theorem flat_bulk (d : α → ℝ) (A : Finset α) :
    bulk (flat d) A = ∏ x ∈ A, (1+d x) := by
  induction A using Finset.induction_on with
  | empty => simp [bulk,flat]
  | @insert x A hx ih =>
    rw [bulk,sum_powerset_insert hx,prod_insert hx,add_mul,one_mul,← ih,bulk,mul_sum]
    exact congrArg (_+·) (sum_congr rfl fun _ hu => prod_insert
      (fun h => hx ((mem_powerset.mp hu) h)) (f:=d))

theorem prod_cost {f g : α → ℝ} (hf : ∀ x ∈ A, 0 ≤ f x) (hg : ∀ x ∈ A, f x ≤ g x) :
    ∏ x ∈ A, f x ≤ ∏ x ∈ A, g x := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert x A hx ih =>
    rw [prod_insert hx,prod_insert hx]
    have ha : ∀ y ∈ A, 0 ≤ f y := fun _ hy => hf _ (mem_insert_of_mem hy)
    have h := hg x (mem_insert_self ..)
    exact mul_le_mul h (ih ha fun _ hy => hg _ (mem_insert_of_mem hy))
      (prod_nonneg ha) ((hf x (mem_insert_self ..)).trans h)

theorem flat_increment (hd : ∀ x ∈ D, 0 ≤ d x) (ha : A ⊆ D) :
    bulk (flat d) A ≤ fee d A := by
  rw [flat_bulk,fee,mul_sum,Real.exp_sum]
  exact prod_cost (fun _ hx => add_nonneg zero_le_one (hd _ (ha hx)))
    fun x hx => by linarith [hd _ (ha hx),Real.add_one_le_exp (4*d x)]

theorem flat_pos (hd : ∀ x ∈ D, 0 ≤ d x) (ha : A ⊆ D) :
    0 < bulk (flat d) A := by
  rw [flat_bulk]
  exact prod_pos fun _ hx => add_pos_of_pos_of_nonneg zero_lt_one (hd _ (ha hx))

theorem flat_law (G : Contact α) (hd : ∀ x ∈ D, 0 ≤ d x) :
    Law G D (flat d) d := by
  refine ⟨fun _ ha => prod_nonneg fun _ hx => hd _ (ha hx),by simp [flat],
    fun _ _ _ _ h => prod_union h.disjoint,?_,?_⟩
  · intro A ha B hb
    have he : bulk (flat d) A = bulk (flat d) (A∩B) * bulk (flat d) (A \ B) := by
      rw [flat_bulk,flat_bulk,flat_bulk,← prod_union]
      · congr 1; ext x; simp
      exact disjoint_left.mpr fun x hx hy => (mem_sdiff.mp hy).2 (mem_inter.mp hx).2
    rw [he]
    apply mul_le_mul_of_nonneg_right _ (flat_pos hd (sdiff_subset.trans ha)).le
    refine (flat_increment hd (inter_subset_left.trans ha)).trans ?_
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg inter_subset_right (fun x hx _ => hd x (hb hx))) (by norm_num)
  intro A ha x hx
  have hh : bulk (flat d) A = (1+d x)*bulk (flat d) (A.erase x) := by
    rw [flat_bulk,flat_bulk,mul_prod_erase _ (fun y => 1+d y) hx]
  rw [hh]
  have hp := hd x (ha hx)
  have hp' := (flat_pos hd ((erase_subset x _).trans ha)).le
  linarith only [mul_nonneg hp hp',mul_nonneg (sq_nonneg (d x)) hp']

end Polymer
end Plaquette
