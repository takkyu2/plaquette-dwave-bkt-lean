module

public import Plaquette.SupportJoin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! An overlap sum still factors between disconnected components if its summands do. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Polymer
open scoped Classical

variable {α : Type} {G : Contact α} {A B D E U V : Finset α} {x y : α}

variable [DecidableEq α] {R : Type} [CommSemiring R]

theorem independent_union (h : Disjoint A B) (hu : U ⊆ A) (hv : V ⊆ B) :
    U∪V=A∪B ↔ U=A ∧ V=B := by
  refine ⟨fun e => ⟨Subset.antisymm hu ?_,Subset.antisymm hv ?_⟩,
    fun ⟨p,q⟩ => by rw [p,q]⟩
  · intro x hx
    have he : x ∈ U∪V := by rw [e]; exact mem_union_left _ hx
    exact (mem_union.mp he).resolve_right (fun a => disjoint_left.mp h hx (hv a))
  intro x hx
  have he : x ∈ U∪V := by rw [e]; exact mem_union_right _ hx
  exact (mem_union.mp he).resolve_left (fun a => disjoint_left.mp h (hu a) hx)

theorem fuse_split (h : Disjoint A B) (F : Finset α → Finset α → R)
    (he : ∀ X ⊆ A, ∀ Y ⊆ B, ∀ U ⊆ A, ∀ V ⊆ B,
      F (X∪Y) (U∪V) = F X U * F Y V) :
    fuse F (A∪B) = fuse F A * fuse F B := by
  rw [fuse,subset_join h,fuse,fuse,sum_mul]
  refine sum_congr rfl fun X hx => ?_
  simp only [subset_join h,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun U hu => ?_
  rw [mul_sum]
  refine sum_congr rfl fun Y hy => ?_
  rw [mul_sum]
  refine sum_congr rfl fun V hv => ?_
  have hx' := mem_powerset.mp hx
  have hy' := mem_powerset.mp hy
  have hu' := mem_powerset.mp hu
  have hv' := mem_powerset.mp hv
  rw [union_union_union_comm]
  simp only [independent_union h (union_subset hx' hu') (union_subset hy' hv'),
    he _ hx' _ hy' _ hu' _ hv']
  by_cases e : X∪U=A <;> by_cases f : Y∪V=B <;> simp [e,f]

end Polymer
end Plaquette
