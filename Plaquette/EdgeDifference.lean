module

public import Plaquette.Difference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Finite differences with an arbitrary, possibly vanishing, reference weight on each missing edge. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Beads

variable {E : Type} [DecidableEq E] {A B I : Finset E} {G : E → ℂ}
    {F f g : Finset E → ℂ}

def pad (G : E → ℂ) (F : Finset E → ℂ) (A D : Finset E) :=
  F D * ∏ e ∈ A \ D, G e

def correction (G : E → ℂ) (F : Finset E → ℂ) (A : Finset E) :=
  mob (pad G F A) A

omit [DecidableEq E] in
theorem mob_mul (c : ℂ) (A : Finset E) (f : Finset E → ℂ) :
    mob (fun D => f D * c) A = mob f A * c := by
  simp only [mob,sum_mul,mul_assoc]

theorem pad_nested (h : I ⊆ A) (hD : B ⊆ I) :
    pad G F A B = pad G F I B * ∏ e ∈ A \ I, G e := by
  have hu : A \ B = I \ B ∪ A \ I := by
    ext i
    simp only [mem_union,mem_sdiff]
    constructor
    · intro he
      by_cases hi : i ∈ I
      · exact .inl ⟨hi,he.2⟩
      exact .inr ⟨he.1,hi⟩
    rintro (he|he)
    · exact ⟨h he.1,he.2⟩
    exact ⟨he.1,mt (@hD i) he.2⟩
  have hd : Disjoint (I \ B) (A \ I) := disjoint_sdiff.mono_left sdiff_subset
  rw [pad,pad,hu,prod_union hd,mul_assoc]

theorem recover (G : E → ℂ) (F : Finset E → ℂ) (A : Finset E) :
    (∑ I ∈ A.powerset, correction G F I * ∏ e ∈ A \ I, G e) = F A := by
  refine (sum_congr rfl (g:=mob (pad G F A)) ?_).trans ?_
  · intro I hI
    rw [correction,← mob_mul]
    exact mob_congr fun B hB => (pad_nested (mem_powerset.mp hI) hB).symm
  simp [mob_total,pad]

theorem mob_product (h : Disjoint A B)
    (he : ∀ U ⊆ A, ∀ V ⊆ B, F (U ∪ V) = f U * g V) :
    mob F (A ∪ B) = mob f A * mob g B := by
  induction A using Finset.induction_on generalizing F f with
  | empty =>
    rw [empty_union,mob_empty]
    simp only [mob,mul_sum]
    exact sum_congr rfl fun V hV => by
      have hu := he ∅ le_rfl V (mem_powerset.mp hV)
      rw [empty_union] at hu
      rw [hu]
      ring
  | @insert i A hi ih =>
    obtain ⟨hb,hd⟩ := disjoint_insert_left.mp h
    have h₁ : ∀ U ⊆ A, ∀ V ⊆ B, F (insert i (U ∪ V)) = f (insert i U) * g V := by
      intro U hU V hV
      rw [← insert_union,he _ (insert_subset_insert i hU) V hV]
    have h₂ : ∀ U ⊆ A, ∀ V ⊆ B, F (U ∪ V) = f U * g V :=
      fun U hU V hV => he U (Subset.trans hU (subset_insert i A)) V hV
    rw [insert_union,mob_insert _ (by simp [hi,hb]),mob_insert _ hi,
      ih hd h₁,ih hd h₂,sub_mul]

theorem factor (h : Disjoint A B)
    (he : ∀ U ⊆ A, ∀ V ⊆ B, F (U ∪ V) = f U * g V) :
    correction G F (A ∪ B) = correction G f A * correction G g B := by
  refine mob_product h ?_
  intro U hU V hV
  have hv := Finset.disjoint_left.mp h
  have hu : (A ∪ B) \ (U ∪ V) = A \ U ∪ B \ V := by
    ext i
    have hh := @hv i
    have hu := @hU i
    have hw := @hV i
    simp only [mem_union,mem_sdiff]
    tauto
  rw [pad,pad,pad,hu,prod_union (h.mono sdiff_subset sdiff_subset),he _ hU _ hV]
  ring

theorem toggle (G f : E → ℂ) (I : Finset E) :
    correction G (fun U => ∏ e ∈ U, f e) I = ∏ e ∈ I, (f e - G e) := by
  simp only [correction,mob,pad,sub_eq_add_neg]
  rw [prod_add]
  refine sum_congr rfl fun U hu => ?_
  rw [prod_neg,card_sdiff_of_subset (mem_powerset.mp hu)]
  ring

end Beads
end Plaquette
