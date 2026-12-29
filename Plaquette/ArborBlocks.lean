module

public import Plaquette.ArborOpen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Product and edge-count identities for a family of disjoint open patches. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Arbor
open Filter Topology Harmonic Polymer Seed.Coat Coarse.Choices Veil Angular
open scoped Classical ComplexConjugate
variable {n N M D : ℕ} {a t b c r : ℝ} {F H : Errors n} {A B S T : Part n} {x y z : Site n}
  {j k : Current n} {e f : Bond n} {θ : Bond n → ℝ}

variable {ι : Type} [DecidableEq ι] {u : ι → Part n}
def Spaced (u : ι → Part n) :=
  ∀ i j, i ≠ j → Apart (near n) (u i) (u j)

omit [DecidableEq ι] in
theorem Spaced.off (h : Spaced u) (s : Finset ι) {i : ι} (hi : i ∉ s) :
    Apart (near n) (u i) (s.biUnion u) := by
  intro e he f hf
  obtain ⟨j,hj,hf'⟩ := mem_biUnion.mp hf
  exact h i j (by rintro rfl; contradiction) _ he _ hf'

theorem attach_one (i : ι) (s : Finset ι) :
    (insert i s).biUnion u = u i ∪ s.biUnion u := by
  ext e
  simp only [mem_biUnion,mem_insert,mem_union]
  constructor
  · rintro ⟨j,h|h,hj⟩
    · exact Or.inl (h ▸ hj)
    exact Or.inr ⟨j,h,hj⟩
  rintro (hi|⟨j,hj,he⟩)
  · exact ⟨i,Or.inl rfl,hi⟩
  exact ⟨j,Or.inr hj,he⟩

theorem Spaced.count (h : Spaced u) (s : Finset ι) :
    (s.biUnion u).card = ∑ i ∈ s, (u i).card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [attach_one,card_union_of_disjoint (h.off _ hi).disjoint,sum_insert hi,ih]

theorem Spaced.split (h : Spaced u) (hF : Inputs F) (s : Finset ι) (N : ℕ) :
    openSum F N (s.biUnion u) = ∏ i ∈ s, openSum F N (u i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (open_factor hF N).unit
  | @insert i s hi ih =>
    rw [attach_one,(open_factor hF N).split _ (subset_univ _) _ (subset_univ _)
      (h.off _ hi),prod_insert hi,ih]

theorem Spaced.value (h : Spaced u) (hF : Inputs F) (hi : ∀ i, Interior (u i))
    (hh : ∀ i, (u i).card < side n) (s : Finset ι) (N : ℕ) :
    finite (mask F) N (s.biUnion u) = ∏ i ∈ s, openSum F N (u i) := by
  have hp : Interior (s.biUnion u) := by
    intro e he
    obtain ⟨i,_,he⟩ := mem_biUnion.mp he
    exact hi _ e he
  rw [hp.equal,h.split (mask_input hF)]
  exact prod_congr rfl fun i _ => mask_short (hh i) F N

end Arbor
end Plaquette
