module

public import Plaquette.EdgeDifference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! An induced matching avoiding a prescribed set of marked vertices. Stars of chosen edges are disjoint. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Beads

variable {E V : Type} [DecidableEq E] [DecidableEq V]
    (A : Finset E) (ends : E → Finset V)

def incident (x : V) := A.filter (fun e => x ∈ ends e)
def star (e : E) := (ends e).biUnion (incident A ends)
def shade (e : E) := (star A ends e).biUnion (star A ends)

structure Sparse : Prop where
  pair : ∀ e ∈ A, (ends e).card = 2
  degree : ∀ x, (incident A ends x).card ≤ 4

variable {A ends} {e f : E}

theorem cover_count {α : Type} {s : Finset α} {r : α → Finset E} {k : ℕ}
    (h : ∀ i ∈ s, (r i).card ≤ k) : (s.biUnion r).card ≤ s.card * k := by
  exact card_biUnion_le.trans ((sum_le_sum h).trans (by simp))

omit [DecidableEq E] in
theorem mem_incident {x : V} : e ∈ incident A ends x ↔ e ∈ A ∧ x ∈ ends e :=
  mem_filter

theorem mem_star : f ∈ star A ends e ↔ f ∈ A ∧ ¬ Disjoint (ends e) (ends f) := by
  simp only [star,mem_biUnion,mem_incident,not_disjoint_iff]
  grind

theorem star_self (h : Sparse A ends) (he : e ∈ A) : e ∈ star A ends e := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (ends e).card by rw [h.pair _ he]; decide)
  exact mem_star.mpr ⟨he,not_disjoint_iff.mpr ⟨x,hx,hx⟩⟩

theorem star_size (h : Sparse A ends) (he : e ∈ A) : (star A ends e).card ≤ 7 := by
  let r := fun x => (incident A ends x).erase e
  have hu : star A ends e ⊆ insert e ((ends e).biUnion r) := by
    intro f hf
    obtain ⟨x,hx,hi⟩ := mem_biUnion.mp hf
    by_cases hfe : f = e
    · exact mem_insert.mpr (.inl hfe)
    exact mem_insert.mpr (.inr (mem_biUnion.mpr ⟨x,hx,mem_erase.mpr ⟨hfe,hi⟩⟩))
  have hp : ∀ x ∈ ends e, (r x).card ≤ 3 := by
    intro x hx
    unfold r
    rw [card_erase_of_mem (mem_incident.mpr ⟨he,hx⟩)]
    have := h.degree x
    omega
  have hn := cover_count hp
  rw [h.pair e he] at hn
  have hh := (card_le_card hu).trans (card_insert_le ..)
  omega

theorem shade_size (h : Sparse A ends) (he : e ∈ A) : (shade A ends e).card ≤ 49 :=
  (cover_count (r:=star A ends) (k:=7) fun _ hf => star_size h (mem_star.mp hf).1).trans
    (Nat.mul_le_mul_right 7 (star_size h he))

theorem packing (h : Sparse A ends) (S : Finset V) :
    ∃ I ⊆ A, (∀ e ∈ I, Disjoint (ends e) S) ∧
      (∀ e ∈ I, ∀ f ∈ I, e ≠ f → Disjoint (star A ends e) (star A ends f)) ∧
        A.card ≤ 4*S.card + 49*I.card := by
  classical
  let Good (I : Finset E) := (∀ e ∈ I, Disjoint (ends e) S) ∧
      (∀ e ∈ I, ∀ f ∈ I, e ≠ f → Disjoint (star A ends e) (star A ends f))
  let bag := A.powerset.filter Good
  have hb : ∅ ∈ bag := by simp [bag,Good]
  obtain ⟨I,hI,hm⟩ := exists_max_image bag card ⟨∅,hb⟩
  obtain ⟨hsub,hg⟩ := mem_filter.mp hI
  have hi := mem_powerset.mp hsub
  refine ⟨I,hi,hg.1,hg.2,?_⟩
  have hc : A ⊆ S.biUnion (incident A ends) ∪ I.biUnion (shade A ends) := by
    intro e he
    rw [mem_union]
    by_cases hu : Disjoint (ends e) S
    swap
    · obtain ⟨x,hx,hs⟩ := not_disjoint_iff.mp hu
      exact .inl (mem_biUnion.mpr ⟨x,hs,mem_incident.mpr ⟨he,hx⟩⟩)
    right
    by_contra hbad
    have hd : ∀ f ∈ I, Disjoint (star A ends e) (star A ends f) := by
      intro f hf
      rw [disjoint_left]
      intro a hae haf
      have ha := mem_star.mp hae
      exact hbad (mem_biUnion.mpr ⟨f,hf,mem_biUnion.mpr
        ⟨a,haf,mem_star.mpr ⟨he,fun hu => ha.2 hu.symm⟩⟩⟩)
    have hn : e ∉ I := fun hi => disjoint_left.mp (hd e hi)
      (star_self h he) (star_self h he)
    have hx : insert e I ∈ bag := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset he hi),?_,?_⟩
      · intro f hf
        rcases mem_insert.mp hf with rfl | h₁
        · exact hu
        exact hg.1 _ h₁
      intro a ha b hb hab
      rcases mem_insert.mp ha with rfl | h₁ <;> rcases mem_insert.mp hb with rfl | h₂
      · exact (hab rfl).elim
      · exact hd _ h₂
      · exact (hd _ h₁).symm
      exact hg.2 a h₁ b h₂ hab
    have ht := hm _ hx
    rw [card_insert_of_notMem hn] at ht
    omega
  have h₁ := cover_count (s:=S) (r:=incident A ends) (k:=4) fun x _ => h.degree x
  have h₂ := cover_count (s:=I) (r:=shade A ends) (k:=49) fun e he => shade_size h (hi he)
  have hu := (card_le_card hc).trans (card_union_le ..)
  omega

theorem induced (h : Sparse A ends) (S : Finset V) (hs : 64*S.card ≤ 2*A.card) :
    ∃ I ⊆ A, (∀ e ∈ I, Disjoint (ends e) S) ∧
      (∀ e ∈ I, ∀ f ∈ I, e ≠ f → Disjoint (star A ends e) (star A ends f)) ∧
        A.card ≤ 64*I.card := by
  obtain ⟨I,hi,hg,hd,hc⟩ := packing h S
  exact ⟨I,hi,hg,hd,by omega⟩

end Beads
end Plaquette
