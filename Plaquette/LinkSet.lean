module

public import Plaquette.HeapRatio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Connected subsets of an abstract contact relation and a distinguished component. Paths include their endpoints. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Polymer
open scoped Classical

variable {α : Type} {G : Contact α} {A B D E U V : Finset α} {x y : α}

inductive Link (G : Contact α) (A : Finset α) : α → α → Prop
  | step {x y : α} (hx : x ∈ A) (hy : y ∈ A) (he : G.hit x y) : Link G A x y
  | join {x y z : α} (h : Link G A x y) (k : Link G A y z) : Link G A x z

theorem Link.left (h : Link G A x y) : x ∈ A := by
  induction h with
  | step hx => exact hx
  | join _ _ ih _ => exact ih

theorem Link.symm (h : Link G A x y) : Link G A y x := by
  induction h with
  | step hx hy he => exact .step hy hx (G.symm he)
  | join _ _ ih ik => exact ik.join ih

theorem Link.right (h : Link G A x y) : y ∈ A := h.symm.left

theorem Link.refl (hx : x ∈ A) : Link G A x x := .step hx hx (G.self x)

theorem Link.lift {β : Type} {H : Contact β} {C : Finset β} {f : α → β}
    (h : Link G A x y) (_hc : ∀ x ∈ A, f x ∈ C)
    (he : ∀ x ∈ A, ∀ y ∈ A, G.hit x y → Link H C (f x) (f y)) : Link H C (f x) (f y) := by
  induction h with
  | step hx hy hxy => exact he _ hx _ hy hxy
  | join _ _ ih ik => exact ih.join ik

theorem Link.sub (h : Link G A x y) (he : A ⊆ B) : Link G B x y :=
  h.lift (f:=id) (fun _ hx => he hx) (fun _ hx _ hy e => .step (he hx) (he hy) e)

def Linked (G : Contact α) (A : Finset α) :=
  A.Nonempty ∧ ∀ x ∈ A, ∀ y ∈ A, Link G A x y

def clump (G : Contact α) (A : Finset α) (x : α) := A.filter fun y => Link G A x y

@[simp] theorem mem_clump : y ∈ clump G A x ↔ Link G A x y :=
  mem_filter.trans ⟨fun h => h.2,fun h => ⟨h.right,h⟩⟩

theorem clump_sub (G : Contact α) (A : Finset α) (x : α) : clump G A x ⊆ A :=
  filter_subset ..

theorem mem_self (G : Contact α) (hx : x ∈ A) : x ∈ clump G A x :=
  mem_clump.mpr (.refl hx)

theorem Link.in_clump (h : Link G A x y) {z : α} (hz : Link G A z x) :
    Link G (clump G A z) x y := by
  induction h with
  | step hx hy hxy => exact .step (mem_clump.mpr hz) (mem_clump.mpr
      (hz.join (.step hx hy hxy))) hxy
  | join h _ ih ik => exact (ih hz).join (ik (hz.join h))

theorem linked_clump (G : Contact α) (hx : x ∈ A) : Linked G (clump G A x) :=
  ⟨⟨x,mem_self G hx⟩,fun _ hu _ hv =>
    ((mem_clump.mp hu).symm.join (mem_clump.mp hv)).in_clump (mem_clump.mp hu)⟩

theorem Linked.pinned (h : Linked G A) (hx : x ∈ A) : clump G A x = A :=
  Subset.antisymm (clump_sub ..) fun y hy => mem_clump.mpr (h.2 x hx y hy)

theorem Linked.single (G : Contact α) (x : α) : Linked G {x} := by
  refine ⟨singleton_nonempty _,fun u hu v hv => ?_⟩
  rw [mem_singleton.mp hu,mem_singleton.mp hv]
  exact .refl (mem_singleton_self _)

end Polymer
end Plaquette
