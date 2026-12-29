module

public import Plaquette.Shell
public import Plaquette.Difference
import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr

/-! An edge component with a specified vertex.
Filling all disjoint edges sums the exterior without taking absolute values. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace Plaquette
namespace Net

variable {n : ℕ} {s t c : Finset (Bond n)} {x y z : Site n} {e : Bond n}

inductive Walk (s : Finset (Bond n)) (x : Site n) : Site n → Prop
  | refl : Walk s x x
  | step {e : Bond n} : e ∈ s → Walk s x e.1 → Walk s x (tip e)
  | back {e : Bond n} : e ∈ s → Walk s x (tip e) → Walk s x e.1

def comp (s : Finset (Bond n)) (x : Site n) := s.filter (fun e => Walk s x e.1)

theorem Walk.trans (h : Walk s x y) (k : Walk s y z) : Walk s x z := by
  induction k with
  | refl => exact h
  | step e _ ih => exact .step e ih
  | back e _ ih => exact .back e ih

theorem Walk.symm (h : Walk s x y) : Walk s y x := by
  induction h with
  | refl => exact .refl
  | step e _ ih => exact (Walk.back e .refl).trans ih
  | back e _ ih => exact (Walk.step e .refl).trans ih

theorem Walk.mono (h : Walk s x y) (hs : s ⊆ t) : Walk t x y := by
  induction h with
  | refl => exact .refl
  | step e _ ih => exact .step (hs e) ih
  | back e _ ih => exact .back (hs e) ih

theorem Walk.const {α : Type} (h : Walk s x y) (v : Site n → α)
    (hv : ∀ e ∈ s, v e.1 = v (tip e)) : v x = v y := by
  induction h with
  | refl => rfl
  | step he _ ih => exact ih.trans (hv _ he)
  | back he _ ih => exact ih.trans (hv _ he).symm

@[simp] theorem mem_comp : e ∈ comp s x ↔ e ∈ s ∧ Walk s x e.1 := mem_filter

theorem comp_sub (s : Finset (Bond n)) (x : Site n) : comp s x ⊆ s := filter_subset _ _

theorem Walk.comp_eq (h : Walk s x y) : comp s x = comp s y := by
  ext e
  exact mem_comp.trans ((and_congr_right fun _ =>
    ⟨fun a => h.symm.trans a, fun a => h.trans a⟩).trans mem_comp.symm)

theorem Walk.reduce (h : Walk s x y) : Walk (comp s x) x y := by
  induction h with
  | refl => exact .refl
  | step he w ih => exact .step (mem_comp.mpr ⟨he,w⟩) ih
  | back he w ih => exact .back (mem_comp.mpr ⟨he,.back he w⟩) ih

@[simp] theorem comp_id (s : Finset (Bond n)) (x : Site n) : comp (comp s x) x = comp s x := by
  exact Subset.antisymm (comp_sub _ _) fun _ he => mem_comp.mpr ⟨he,(mem_comp.mp he).2.reduce⟩

def vertices (c : Finset (Bond n)) : Finset (Site n) :=
  c.image Prod.fst ∪ c.image tip

def starAt (x : Site n) : Finset (Bond n) :=
  { (x,false), (x,true), (x-step false,false), (x-step true,true) }

def forbidden (x : Site n) (c : Finset (Bond n)) : Finset (Bond n) :=
  (insert x (vertices c)).biUnion starAt

def outside (x : Site n) (c : Finset (Bond n)) : Finset (Bond n) :=
  univ \ forbidden x c

theorem star_iff : e ∈ starAt x ↔ e.1 = x ∨ tip e = x := by
  rcases e with ⟨y,b⟩
  cases b <;> simp [starAt, tip, eq_sub_iff_add_eq]

theorem left (he : e ∈ c) : e.1 ∈ vertices c :=
  mem_union_left _ (mem_image_of_mem _ he)

theorem right (he : e ∈ c) : tip e ∈ vertices c :=
  mem_union_right _ (mem_image_of_mem _ he)

theorem mem_outside : e ∈ outside x c ↔
    e.1 ∉ insert x (vertices c) ∧ tip e ∉ insert x (vertices c) := by
  simp only [outside, mem_sdiff, mem_univ, true_and, forbidden, mem_biUnion, star_iff]
  exact ⟨fun h => ⟨fun a => h ⟨_,a,.inl rfl⟩, fun a => h ⟨_,a,.inr rfl⟩⟩,
    fun h ⟨_,ha,e⟩ => e.elim (fun b => h.1 (b.symm ▸ ha)) (fun b => h.2 (b.symm ▸ ha))⟩

theorem disjoint_out (x : Site n) (c : Finset (Bond n)) : Disjoint c (outside x c) :=
  disjoint_left.mpr fun _ he ho => (mem_outside.mp ho).1 (mem_insert_of_mem (left he))

theorem walk_of_vertex (h : y ∈ insert x (vertices (comp s x))) : Walk s x y := by
  rcases mem_insert.mp h with h|h
  · subst y; exact .refl
  rcases mem_union.mp h with h|h
  · obtain ⟨e,he,rfl⟩ := mem_image.mp h
    exact (mem_comp.mp he).2
  · obtain ⟨e,he,rfl⟩ := mem_image.mp h
    exact .step (comp_sub _ _ he) (mem_comp.mp he).2

theorem rest_out (s : Finset (Bond n)) (x : Site n) : s \ comp s x ⊆ outside x (comp s x) := by
  intro e he
  obtain ⟨hs,hc⟩ := mem_sdiff.mp he
  refine mem_outside.mpr ⟨fun h => hc (mem_comp.mpr ⟨hs, walk_of_vertex h⟩),
    fun h => hc (mem_comp.mpr ⟨hs,.back hs (walk_of_vertex h)⟩)⟩

theorem union_walk (ho : t ⊆ outside x c) (h : Walk (c ∪ t) x y) :
    y ∈ insert x (vertices c) := by
  induction h with
  | refl => exact mem_insert_self ..
  | step he _ ih =>
    rcases mem_union.mp he with he|he
    · exact mem_insert_of_mem (right he)
    · exact False.elim ((mem_outside.mp (ho he)).1 ih)
  | back he _ ih =>
    rcases mem_union.mp he with he|he
    · exact mem_insert_of_mem (left he)
    · exact False.elim ((mem_outside.mp (ho he)).2 ih)

theorem comp_union (hc : comp c x = c) (ho : t ⊆ outside x c) : comp (c ∪ t) x = c := by
  apply Subset.antisymm
  · intro e he
    obtain ⟨hs,w⟩ := mem_comp.mp he
    exact (mem_union.mp hs).elim id (fun h => False.elim
      ((mem_outside.mp (ho h)).1 (union_walk ho w)))
  · intro e he
    exact mem_comp.mpr ⟨mem_union_left _ he,
      (mem_comp.mp (show e ∈ comp c x by rw [hc]; exact he)).2.mono subset_union_left⟩

theorem stars_card (x : Site n) : (starAt x).card ≤ 4 := by
  unfold starAt
  refine (card_insert_le ..).trans (Nat.succ_le_succ ?_)
  refine (card_insert_le ..).trans (Nat.succ_le_succ ?_)
  refine (card_insert_le ..).trans (Nat.succ_le_succ ?_)
  simp

theorem forbidden_card (x : Site n) (c : Finset (Bond n)) :
    (forbidden x c).card ≤ 8 * c.card + 4 := by
  have h := card_union_le (c.image Prod.fst) (c.image tip)
  have hv : (vertices c).card ≤ 2 * c.card :=
    h.trans ((Nat.add_le_add card_image_le card_image_le).trans_eq (two_mul _).symm)
  refine card_biUnion_le.trans ((sum_le_sum (fun v _ => stars_card v)).trans ?_)
  rw [sum_const, smul_eq_mul]
  have := card_insert_le x (vertices c)
  omega

end Net
end Plaquette
