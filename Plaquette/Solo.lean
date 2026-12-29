module

public import Plaquette.PressGas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Isolated members of a set. Replacing the weight of a singleton cannot affect a nonsingleton connected term. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Polymer
open scoped Classical

variable {α : Type} {G : Contact α} {A B D E U V : Finset α} {x y : α}
variable [DecidableEq α] {R : Type} [CommSemiring R] {f g : Finset α → R} {u v : α → R}


def solo (G : Contact α) (U : Finset α) :=
  U.filter fun x => ∀ y ∈ U, G.hit x y → x = y

def rest (G : Contact α) (U : Finset α) := U \ solo G U

@[simp] theorem mem_solo : x ∈ solo G U ↔ x ∈ U ∧ ∀ y ∈ U, G.hit x y → x = y := mem_filter

theorem solo_sub (G : Contact α) (U : Finset α) : solo G U ⊆ U := filter_subset ..

theorem rest_sub (G : Contact α) (U : Finset α) : rest G U ⊆ U := sdiff_subset

theorem Fits.solo (h : Fits G U) : Polymer.solo G U = U :=
  Subset.antisymm (solo_sub G U) fun x hx => mem_solo.mpr ⟨hx,h x hx⟩

theorem fits_solo (G : Contact α) (U : Finset α) : Fits G (solo G U) :=
  fun _ hx y hy => (mem_solo.mp hx).2 y ((solo_sub G U) hy)

theorem solo_iff (h : A ⊆ U) :
    A ⊆ solo G U ↔ Fits G A ∧ Apart G A (U \ A) := by
  refine ⟨fun e => ⟨(fits_solo G U).sub e,fun x hx y hy p =>
    (mem_sdiff.mp hy).2 (((mem_solo.mp (e hx)).2 y (mem_sdiff.mp hy).1 p) ▸ hx)⟩,?_⟩
  rintro ⟨hs,he⟩ x hx
  refine mem_solo.mpr ⟨h hx,fun y hy p => ?_⟩
  by_cases hya : y ∈ A
  · exact hs _ hx _ hya p
  exact False.elim (he x hx y (mem_sdiff.mpr ⟨hy,hya⟩) p)

theorem Apart.keep (h : Apart G A B) : solo G A ⊆ solo G (A∪B) := by
  intro x hx
  obtain ⟨hx,he⟩ := mem_solo.mp hx
  refine mem_solo.mpr ⟨mem_union_left _ hx,fun y hy p => ?_⟩
  exact he y ((mem_union.mp hy).resolve_right fun hy => h x hx y hy p) p

theorem Apart.solo (h : Apart G A B) :
    Polymer.solo G (A∪B) = Polymer.solo G A ∪ Polymer.solo G B := by
  refine Subset.antisymm (fun x hx => ?_) (union_subset h.keep (by rw [union_comm]; exact h.symm.keep))
  obtain ⟨hx,he⟩ := mem_solo.mp hx
  rcases mem_union.mp hx with hx|hx
  · exact mem_union_left _ (mem_solo.mpr ⟨hx,fun _ hy => he _ (mem_union_left _ hy)⟩)
  exact mem_union_right _ (mem_solo.mpr ⟨hx,fun _ hy => he _ (mem_union_right _ hy)⟩)

theorem Apart.rest (h : Apart G A B) :
    Polymer.rest G (A∪B) = Polymer.rest G A ∪ Polymer.rest G B := by
  unfold Polymer.rest
  rw [h.solo]
  ext x
  have hh : x ∈ A → x ∉ Polymer.solo G B :=
    fun hx hy => disjoint_left.mp h.disjoint hx (mem_solo.mp hy).1
  have hi : x ∈ B → x ∉ Polymer.solo G A :=
    fun hx hy => disjoint_left.mp h.disjoint (mem_solo.mp hy).1 hx
  simp only [mem_union,mem_sdiff]
  tauto

theorem solo_rest (G : Contact α) (U : Finset α) : Apart G (solo G U) (rest G U) :=
  ((solo_iff (solo_sub G U)).mp (Subset.refl _)).2

end Polymer
end Plaquette
