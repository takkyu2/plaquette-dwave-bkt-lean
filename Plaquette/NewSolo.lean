module

public import Plaquette.Solo
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Change the weight of isolated elements while preserving the factor rule. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Polymer
open scoped Classical

variable {α : Type} {G : Contact α} {A B D E U V : Finset α} {x y : α}
variable [DecidableEq α] {R : Type} [CommSemiring R] {f g : Finset α → R} {u v : α → R}


def renew (G : Contact α) (f : Finset α → R) (u : α → R) (A : Finset α) :=
  (∏ x ∈ solo G A, u x) * f (rest G A)

theorem Factor.renew (h : Factor G D f) (u : α → R) :
    Factor G D (Polymer.renew G f u) := by
  refine ⟨by simp [Polymer.renew,solo,rest,h.unit],?_⟩
  intro A ha B hb he
  unfold Polymer.renew
  rw [he.solo,he.rest,prod_union (he.disjoint.mono (solo_sub G A) (solo_sub G B)),
    h.split _ ((rest_sub G A).trans ha) _ ((rest_sub G B).trans hb)
      (he.sub (rest_sub G A) (rest_sub G B)),mul_mul_mul_comm]

theorem Fits.renew (h : Fits G A) (he : f ∅ = 1) (u : α → R) :
    Polymer.renew G f u A = ∏ x ∈ A, u x := by
  simp [Polymer.renew,rest,h.solo,he]

theorem Factor.fits (h : Factor G D f) (ha : A ⊆ D) (he : Fits G A) :
    f A = ∏ x ∈ A, f {x} := by
  induction A using Finset.induction_on with
  | empty => rw [prod_empty,h.unit]
  | @insert x A hx ih =>
    obtain ⟨hg,hi⟩ := (fits_insert hx).mp he
    have hh : Apart G {x} A := by simpa [Apart]
    have hs := (subset_insert x A).trans ha
    rw [prod_insert hx,← singleton_union,
      h.split _ (singleton_subset_iff.mpr (ha (mem_insert_self ..))) _ hs hh,ih hs hg]

theorem Factor.change (h : Factor G D f) (ha : A ⊆ D) :
    f A = Polymer.renew G f (fun x => f {x}) A := by
  have hs := (solo_sub G A).trans ha
  have he := h.split _ hs _ ((rest_sub G A).trans ha) (solo_rest G A)
  rw [show solo G A ∪ rest G A = A from union_sdiff_of_subset (solo_sub ..),
    h.fits hs (fits_solo G A)] at he
  exact he

theorem solo_remove (ha : A ⊆ solo G U) :
    solo G (U \ A) = solo G U \ A ∧ rest G (U \ A) = rest G U := by
  have hh := ha.trans (solo_sub ..)
  obtain ⟨hf,he⟩ := (solo_iff hh).mp ha
  have hs := he.solo
  have ht := he.rest
  rw [union_sdiff_of_subset hh,hf.solo] at hs
  rw [union_sdiff_of_subset hh,show rest G A = ∅ by simp [rest,hf.solo],empty_union] at ht
  refine ⟨?_,ht.symm⟩
  conv_rhs => rw [hs]
  rw [union_sdiff_cancel_left (he.disjoint.mono_right (solo_sub ..))]

theorem renew_add (G : Contact α) (A : Finset α) (f : Finset α → R) (u v : α → R) :
    renew G f (u+v) A = ∑ U ∈ (solo G A).powerset,
      (∏ x ∈ U, v x) * renew G f u (A \ U) := by
  rw [renew,show u+v=v+u from add_comm ..]
  simp only [Pi.add_apply]
  rw [prod_add,sum_mul]
  refine sum_congr rfl fun U hu => ?_
  obtain ⟨hs,he⟩ := solo_remove (mem_powerset.mp hu)
  rw [renew,hs,he,mul_assoc]

end Polymer
end Plaquette
