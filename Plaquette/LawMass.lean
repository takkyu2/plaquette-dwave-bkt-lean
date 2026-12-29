module

public import Plaquette.PinJoin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A local bound on connected weights from a positive sum over all subsets and a bound for deleting vertices. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Polymer
open scoped Classical

variable {α : Type} {G : Contact α} {A B D E U V : Finset α} {x y : α}

variable [DecidableEq α] {f : Finset α → ℝ} {d : α → ℝ}

def bulk (f : Finset α → ℝ) (A : Finset α) := ∑ U ∈ A.powerset, f U

structure Law (G : Contact α) (D : Finset α) (f : Finset α → ℝ) (d : α → ℝ) : Prop where
  nonneg : ∀ A ⊆ D, 0 ≤ f A
  unit : f ∅ = 1
  split : ∀ A ⊆ D, ∀ B ⊆ D, Apart G A B → f (A∪B) = f A * f B
  drop : ∀ A ⊆ D, ∀ B ⊆ D, bulk f A ≤ fee d B * bulk f (A \ B)
  occurs : ∀ A ⊆ D, ∀ x ∈ A, bulk f A - bulk f (A.erase x) ≤ 2*d x * bulk f A

theorem Law.pos (h : Law G D f d) (ha : A ⊆ D) : 0 < bulk f A :=
  lt_of_lt_of_le (by rw [h.unit]; exact zero_lt_one : 0 < f ∅)
    (single_le_sum (fun U hu => h.nonneg U ((mem_powerset.mp hu).trans ha))
      (mem_powerset.mpr (empty_subset _)))

theorem Law.mono (h : Law G D f d) (ha : A ⊆ B) (hb : B ⊆ D) :
    bulk f A ≤ bulk f B :=
  sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr ha)
    (fun U hu _ => h.nonneg U ((mem_powerset.mp hu).trans hb))

theorem Law.linked (h : Law G D f d) (hx : x ∈ D) :
    ∑ U ∈ pinned G D x, f U / fee d (fringe G D U) ≤ 2*d x := by
  have hh := h.occurs _ (Subset.refl _) x hx
  have he := sum_all_pin G D x f
  apply le_of_mul_le_mul_right _ (h.pos (Subset.refl D))
  rw [sum_mul]
  refine le_trans ?_ hh
  rw [bulk,bulk,he,add_sub_cancel_right]
  refine sum_le_sum fun U hu => ?_
  obtain ⟨hs,_,_⟩ := mem_pinned.mp hu
  have hD := h.drop D (Subset.refl _) (fringe G D U) (filter_subset ..)
  rw [← exterior_eq] at hD
  refine le_trans (b:=f U * bulk f (exterior G D U)) ?_ ?_
  · rw [← he]
    change f U / fee d (fringe G D U) * bulk f D ≤ _
    rw [div_mul_eq_mul_div,div_le_iff₀ (fee_pos ..)]
    rw [mul_right_comm _ (bulk f (exterior G D U)), mul_assoc]
    exact mul_le_mul_of_nonneg_left hD (h.nonneg _ hs)
  rw [bulk,mul_sum]
  exact le_of_eq (sum_congr rfl fun V hv =>
    (h.split U hs V ((mem_powerset.mp hv).trans (filter_subset ..))
      ((apart_exterior G D U).sub (Subset.refl _) (mem_powerset.mp hv))).symm)

theorem Sparse.law {H : Contact α} (h : Sparse G d D)
    (he : ∀ x ∈ D, ∀ y ∈ D, G.hit x y → H.hit x y) : Law H D (heap G d) d := by
  refine ⟨fun _ _ => norm_nonneg _,heap_empty G d,?_,
    fun _ ha _ hb => h.heap_delete ha hb,fun _ ha _ hx => h.heap_occurs ha hx⟩
  intro A ha B hb hab
  exact Apart.heap (G:=G) (fun x hx y hy e => hab x hx y hy (he x (ha hx) y (hb hy) e)) d

end Polymer
end Plaquette
