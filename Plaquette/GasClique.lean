module

public import Plaquette.SeparableGas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A contact clique can contribute at most one element. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Polymer
open scoped Classical

variable {α : Type} {G : Contact α} {A B D E U V : Finset α} {x y : α}
variable [DecidableEq α] {R : Type} [CommSemiring R] {f g : Finset α → R} {u v : α → R}


def Clique (G : Contact α) (A : Finset α) := ∀ x ∈ A, ∀ y ∈ A, G.hit x y

omit [DecidableEq α] in
theorem gas_congr (h : ∀ x ∈ D, u x = v x) (G : Contact α) :
    gas G u D = gas G v D := by
  refine sum_congr rfl fun U hu => ?_
  have he := prod_congr rfl fun x hx => h x ((mem_powerset.mp hu) hx)
  rw [term,he,term]

theorem gas_erase (hx : x ∈ D) (G : Contact α) (u : α → R) :
    gas G u D = gas G u (D.erase x) + u x * gas G u (D \ hood G D x) := by
  have he := gas_insert (erase_subset x D) (notMem_erase _ _) G u
  have hs : D.erase x \ hood G D x = D \ hood G D x := by
    ext y; by_cases hy : y = x <;> simp [hy,hx,G.self]
  rwa [insert_erase hx,hs] at he

theorem gas_clique (ha : A ⊆ D) (h : Clique G A) (u : α → R) :
    gas G u D = (∑ x ∈ A, u x * gas G u (D \ hood G D x)) + gas G u (D \ A) := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert x A hx ih =>
    have hi := mem_insert_self x A
    have hs := (subset_insert x A).trans ha
    have hh : Clique G A :=
      fun _ hv _ hw => h _ (mem_insert_of_mem hv) _ (mem_insert_of_mem hw)
    have he : insert x A ∪ hood G D x = hood G D x :=
      union_eq_right.mpr fun y hy => mem_hood.mpr ⟨ha hy,h x hi y hy⟩
    have hu := gas_delete (Subset.refl D) hi G u
    rw [erase_insert hx,ite_eq_left (ha hi),he] at hu
    rw [ih hs hh,hu,sum_insert hx]
    ac_rfl

omit [DecidableEq α] in
theorem gas_invariant {H : Contact α} (hu : ∀ x ∈ D, ∀ y ∈ D, G.hit x y ↔ H.hit x y)
    (w : α → R) : gas G w D = gas H w D := by
  refine sum_congr rfl fun A ha => ?_
  have hs := mem_powerset.mp ha
  have he : Fits G A ↔ Fits H A :=
    ⟨fun g x hx y hy e => g x hx y hy ((hu x (hs hx) y (hs hy)).mpr e),
      fun g x hx y hy e => g x hx y hy ((hu x (hs hx) y (hs hy)).mp e)⟩
  simp only [term,he]

end Polymer
end Plaquette
