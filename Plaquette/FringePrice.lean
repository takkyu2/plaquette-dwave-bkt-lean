module

public import Plaquette.LawProd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Pay for the neighborhood of a connected component one occupied vertex at a time. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Polymer
open scoped Classical

variable {α : Type} {G : Contact α} {A B D E U V : Finset α} {x y : α}

theorem cover_sum {β : Type} {s : Finset β} {T : α → Finset β} {f : β → ℝ}
    (ht : ∀ x ∈ A, ∀ y ∈ T x, 0 ≤ f y) (hs : ∀ y ∈ s, ∃ x ∈ A, y ∈ T x) :
    ∑ y ∈ s, f y ≤ ∑ x ∈ A, ∑ y ∈ T x, f y := by
  classical
  let D := A.biUnion T
  have hu : s ⊆ D := fun _ hy => mem_biUnion.mpr (hs _ hy)
  have hp (y : β) (hy : y ∈ D) : 0 ≤ f y := by
    obtain ⟨x,hx,h⟩ := mem_biUnion.mp hy
    exact ht x hx y h
  refine (sum_le_sum_of_subset_of_nonneg hu (fun y hy _ => hp y hy)).trans ?_
  have he (x : α) (hx : x ∈ A) :
      ∑ y ∈ T x, f y = ∑ y ∈ D, if y ∈ T x then f y else 0 := by
    rw [← sum_filter]
    congr 1
    ext y; by_cases hy : y ∈ T x
    · simp [hy,show y ∈ D from mem_biUnion.mpr ⟨x,hx,hy⟩]
    simp [hy]
  rw [sum_congr rfl he,sum_comm]
  refine sum_le_sum fun y hy => ?_
  obtain ⟨x,hx,h⟩ := mem_biUnion.mp hy
  exact le_trans (by rw [ite_eq_left h] : f y ≤ if y ∈ T x then f y else 0)
    (single_le_sum (f:=fun z => if y ∈ T z then f y else 0)
      (fun _ _ => ite_nonneg (hp y hy) le_rfl) hx)

variable [DecidableEq α] {d r : α → ℝ} {f : Finset α → ℝ}

omit [DecidableEq α] in
theorem fee_fringe (hd : ∀ x ∈ D, 0 ≤ d x)
    (hr : ∀ x ∈ D, 4*∑ y ∈ hood G D x, d y ≤ r x) (ha : A ⊆ D) :
    fee d (fringe G D A) ≤ ∏ x ∈ A, Real.exp (r x) := by
  have he : ∑ y ∈ fringe G D A, d y ≤ ∑ x ∈ A, ∑ y ∈ hood G D x, d y := by
    refine cover_sum (fun _ _ y hy => hd y (mem_hood.mp hy).1) ?_
    intro y hy
    obtain ⟨hy,x,hx,h⟩ := mem_fringe.mp hy
    exact ⟨x,hx,mem_hood.mpr ⟨hy,h⟩⟩
  rw [fee,← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  refine (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  rw [mul_sum]
  exact sum_le_sum fun _ hx => hr _ (ha hx)

theorem Law.paid (h : Law G D f d) (hd : ∀ x ∈ D, 0 ≤ d x)
    (hr : ∀ x ∈ D, 4*∑ y ∈ hood G D x, d y ≤ r x) (hx : x ∈ D) :
    ∑ A ∈ pinned G D x, f A / (∏ y ∈ A, Real.exp (r y)) ≤ 2*d x := by
  refine le_trans ?_ (h.linked hx)
  refine sum_le_sum fun A ha => ?_
  have he := (mem_pinned.mp ha).1
  exact div_le_div_of_nonneg_left (h.nonneg _ he) (fee_pos ..) (fee_fringe hd hr he)

end Polymer
end Plaquette
