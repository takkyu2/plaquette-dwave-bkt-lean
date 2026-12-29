module

public import Plaquette.Elbow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Activated elbows never straddle two separated sets of bonds. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Elbow
open Filter Topology Harmonic Seed.Coat Coarse.Choices Polymer Veil Arbor
open scoped Classical
variable {n d D i : ℕ} {a b r t : ℝ} {x y : Site n} {e f : Bond n}
  {A B S T : Part n} {u v j : Current n}
variable {p q : Mark n} {P Q : Group n} {l : Form}
variable {F : Family n}

open Height Coarse Coarse.Background Seed

def available (l : Form) (A : Part n) : Group n :=
  ((Stem.available l.left A) ×ˢ (univ : Finset Bool)).filter fun p =>
    other l p ∈ Stem.available l.right A

theorem active : p ∈ available l A ↔ p.1 ∈ Stem.available l.left A ∧
    other l p ∈ Stem.available l.right A := by simp [available]

theorem present : p ∈ available l A ↔ legs l p ⊆ A := by
  rw [active,legs,union_subset_iff,Stem.active,Stem.active]

theorem active_bound (l : Form) (A : Part n) : (available l A).card ≤ 8*A.card := by
  refine (card_filter_le ..).trans ?_
  rw [card_product,card_univ,Fintype.card_bool]
  have hh := Stem.active_bound l.left A
  omega

theorem every (l : Form) (n : ℕ) : available l (univ : Part n) = univ := by
  ext
  rw [present]
  exact iff_of_true (subset_univ _) (mem_univ _)

theorem touches (l : Form) (p : Mark n) : (legs l p).card ≤ l.length :=
  (card_union_le ..).trans (Nat.add_le_add (Stem.touches ..) (Stem.touches ..))

theorem nearby (he : e ∈ A) {z : Site n} (hz : z = e.1 ∨ z = tip e) :
    Near (region seats A) 1 z := by
  refine ⟨e.1,into_region seats he (head_seat _),?_⟩
  rcases hz with rfl|rfl
  · simp [R_zero]
  simpa [tip,R_zero] using (R_step (0:Site n) e.2).1

theorem close_pole {m : Stem.Mark n} (h : m ∈ Stem.available D A) :
    Near (region seats A) 1 (pole m) :=
  nearby (Stem.active.mp h (Stem.anchor D m)) (by unfold pole;split <;> simp)

theorem close_first (h : p ∈ available l A) :
    Near (region seats A) 1 (first l p) := by
  refine nearby (Stem.contained.mp (Stem.active.mp (active.mp h).1) _ le_rfl) ?_
  rw [first,tip_eq]
  split <;> simp

theorem separate (h : Apart (near n) A B) (hx : Near (region seats A) 1 x)
    (hy : Near (region seats B) 1 x) : False := by
  have hi := (apart_region h).separate (show 1+1+0 ≤ Coarse.reach 0 by
    norm_num [Coarse.reach,spanR]) hx hy
  simp [R_zero] at hi

theorem available_mono (h : A ⊆ B) : available l A ⊆ available l B :=
  fun _ hp => present.mpr ((present.mp hp).trans h)

theorem active_disjoint (h : Disjoint A B) : Disjoint (available l A) (available l B) :=
  disjoint_left.mpr fun _ hp hq => disjoint_left.mp (Stem.active_disjoint h)
    (active.mp hp).1 (active.mp hq).1

theorem active_union (l : Form) (h : Apart (near n) A B) :
    available l (A∪B) = available l A ∪ available l B := by
  refine Subset.antisymm ?_ (union_subset (available_mono subset_union_left)
    (available_mono subset_union_right))
  intro p hp
  rw [active,Stem.active_union _ h,Stem.active_union _ h,mem_union,mem_union] at hp
  rcases hp with ⟨h₁|h₁,h₂|h₂⟩
  · exact mem_union_left _ (active.mpr ⟨h₁,h₂⟩)
  · exact (separate h (close_pole h₁) (by simpa only [other,root] using close_pole h₂)).elim
  · exact (separate h.symm (close_pole h₁) (by simpa only [other,root] using close_pole h₂)).elim
  exact mem_union_right _ (active.mpr ⟨h₁,h₂⟩)

end Elbow
end Plaquette
