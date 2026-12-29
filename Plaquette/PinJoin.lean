module

public import Plaquette.LinkSet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The unique component seen by a given vertex. Summing over the complement of its neighborhood is exact. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Polymer
open scoped Classical

variable {α : Type} {G : Contact α} {A B D E U V : Finset α} {x y : α}

variable [DecidableEq α]

theorem Apart.stays (h : Apart G A B) (p : Link G (A∪B) x y) (hx : x ∈ A) :
    Link G A x y := by
  induction p with
  | step _ hy he =>
    rcases mem_union.mp hy with hy|hy
    · exact .step hx hy he
    exact False.elim (h _ hx _ hy he)
  | join _ _ ih ik => exact (ih hx).join (ik (ih hx).right)

theorem Apart.clump (h : Apart G A B) (hx : x ∈ A) :
    Polymer.clump G (A∪B) x = Polymer.clump G A x := by
  ext y
  rw [mem_clump,mem_clump]
  exact ⟨fun p => h.stays p hx,fun p => p.sub subset_union_left⟩

theorem split_clump (G : Contact α) (A : Finset α) (x : α) :
    Apart G (clump G A x) (A \ clump G A x) := by
  intro u hu v hv he
  exact (mem_sdiff.mp hv).2
    (mem_clump.mpr ((mem_clump.mp hu).join (.step (mem_clump.mp hu).right (mem_sdiff.mp hv).1 he)))

def pinned (G : Contact α) (D : Finset α) (x : α) :=
  D.powerset.filter fun A => x ∈ A ∧ Linked G A

@[simp] theorem mem_pinned : A ∈ pinned G D x ↔ A ⊆ D ∧ x ∈ A ∧ Linked G A := by
  simp [pinned]

theorem sum_pin {R : Type} [AddCommMonoid R] (G : Contact α) (D : Finset α) (x : α)
    (f : Finset α → R) :
    ∑ U ∈ D.powerset with x ∈ U, f U =
      ∑ A ∈ pinned G D x, ∑ B ∈ (exterior G D A).powerset, f (A∪B) := by
  have hh : ∀ U ∈ D.powerset.filter (fun U => x ∈ U), clump G U x ∈ pinned G D x := by
    intro U hu
    obtain ⟨hs,hx⟩ := mem_filter.mp hu
    exact mem_pinned.mpr ⟨(clump_sub G U x).trans (mem_powerset.mp hs),
      mem_self G hx,linked_clump G hx⟩
  rw [← sum_fiberwise_of_maps_to (g:=fun U => clump G U x) hh]
  refine sum_congr rfl fun A ha => Eq.symm ?_
  obtain ⟨hs,hx,hp⟩ := mem_pinned.mp ha
  have hb (B : Finset α) (hB : B ∈ (exterior G D A).powerset) : Apart G A B :=
    (apart_exterior G D A).sub (Subset.refl _) (mem_powerset.mp hB)
  refine sum_bij (fun B _ => A∪B) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro B hB
    have ht : B ⊆ D := (mem_powerset.mp hB).trans (filter_subset ..)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (union_subset hs ht),mem_union_left _ hx⟩,
      ((hb _ hB).clump hx).trans (hp.pinned hx)⟩
  · intro B hB C hC e
    have ht := congrArg (fun U => U \ A) e
    simpa only [union_sdiff_cancel_left (hb B hB).disjoint,union_sdiff_cancel_left
      (hb C hC).disjoint] using ht
  intro U hu
  obtain ⟨hm,he⟩ := mem_filter.mp hu
  have hv := mem_powerset.mp (mem_filter.mp hm).1
  subst A
  exact ⟨U \ clump G U x,mem_powerset.mpr
    ((apart_subset (sdiff_subset.trans hv)).mp (split_clump G U x)),
    union_sdiff_of_subset (clump_sub G U x)⟩

theorem sum_all_pin {R : Type} [AddCommMonoid R] (G : Contact α) (D : Finset α) (x : α)
    (f : Finset α → R) :
    ∑ U ∈ D.powerset, f U =
      (∑ A ∈ pinned G D x, ∑ B ∈ (exterior G D A).powerset, f (A∪B)) +
      ∑ U ∈ (D.erase x).powerset, f U := by
  have he : (D.erase x).powerset = D.powerset.filter (fun U => x ∉ U) := by
    ext U
    rw [mem_filter,mem_powerset,mem_powerset]
    exact ⟨fun h => ⟨h.trans (erase_subset _ _),fun hx => notMem_erase x D (h hx)⟩,
      fun ⟨h,hx⟩ y hy => mem_erase.mpr ⟨fun e => hx (e ▸ hy),h hy⟩⟩
  rw [← sum_pin,he,sum_filter_add_sum_filter_not]

end Polymer
end Plaquette
