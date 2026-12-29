module

public import Plaquette.Difference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! An abstract hard-core gas. Contacts include self-contact, and a set is compatible if all its contacts are diagonal. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Polymer
open scoped Classical


structure Contact (α : Type) where
  hit : α → α → Prop
  self : ∀ x, hit x x
  symm : ∀ {x y}, hit x y → hit y x

variable {α : Type} {G : Contact α} {A B D E U V : Finset α} {x y : α}

def Apart (G : Contact α) (A B : Finset α) :=
  ∀ x ∈ A, ∀ y ∈ B, ¬G.hit x y

def Fits (G : Contact α) (A : Finset α) :=
  ∀ x ∈ A, ∀ y ∈ A, G.hit x y → x = y

def hood (G : Contact α) (D : Finset α) (x : α) := D.filter (G.hit x)
def fringe (G : Contact α) (D A : Finset α) :=
  D.filter fun y => ∃ x ∈ A, G.hit x y
def exterior (G : Contact α) (D A : Finset α) :=
  D.filter fun y => ∀ x ∈ A, ¬G.hit x y

@[simp] theorem mem_hood : y ∈ hood G D x ↔ y ∈ D ∧ G.hit x y := mem_filter
@[simp] theorem mem_fringe : y ∈ fringe G D A ↔ y ∈ D ∧ ∃ x ∈ A, G.hit x y := mem_filter
@[simp] theorem mem_exterior : y ∈ exterior G D A ↔ y ∈ D ∧ ∀ x ∈ A, ¬G.hit x y := mem_filter

theorem Apart.symm (h : Apart G A B) : Apart G B A :=
  fun y hy x hx e => h x hx y hy (G.symm e)

theorem Apart.disjoint (h : Apart G A B) : Disjoint A B :=
  disjoint_left.mpr fun x hx hy => h x hx x hy (G.self x)

theorem Apart.sub (h : Apart G A B) (hu : U ⊆ A) (hv : V ⊆ B) : Apart G U V :=
  fun x hx y hy => h x (hu hx) y (hv hy)

theorem apart_exterior (G : Contact α) (D A : Finset α) :
    Apart G A (exterior G D A) := fun x hx _ hy => (mem_exterior.mp hy).2 x hx

theorem apart_subset (h : B ⊆ D) : Apart G A B ↔ B ⊆ exterior G D A :=
  ⟨fun hab _ hy => mem_exterior.mpr ⟨h hy,fun x hx => hab x hx _ hy⟩,
   fun he => (apart_exterior G D A).sub (Subset.refl _) he⟩

theorem Fits.sub (h : Fits G A) (hu : U ⊆ A) : Fits G U :=
  fun x hx y hy => h x (hu hx) y (hu hy)

variable [DecidableEq α]

theorem Apart.fits (h : Apart G A B) : Fits G (A∪B) ↔ Fits G A ∧ Fits G B := by
  refine ⟨fun g => ⟨g.sub subset_union_left,g.sub subset_union_right⟩,?_⟩
  rintro ⟨p,q⟩ x hx y hy e
  rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
  · exact p x hx y hy e
  · exact False.elim (h x hx y hy e)
  · exact False.elim (h.symm x hx y hy e)
  · exact q x hx y hy e

theorem fits_insert (hx : x ∉ A) :
    Fits G (insert x A) ↔ Fits G A ∧ ∀ y ∈ A, ¬G.hit x y := by
  refine ⟨fun p => ⟨p.sub (subset_insert ..),fun y hy e =>
    hx ((p x (mem_insert_self ..) y (mem_insert_of_mem hy) e).symm ▸ hy)⟩,?_⟩
  rintro ⟨p,q⟩
  have ha : Apart G {x} A := by simpa [Apart]
  rw [← singleton_union,ha.fits]
  exact ⟨by simp [Fits],p⟩

theorem exterior_eq : exterior G D A = D \ fringe G D A := by
  ext y
  by_cases hy : y ∈ D <;> simp [hy]

end Polymer
end Plaquette
