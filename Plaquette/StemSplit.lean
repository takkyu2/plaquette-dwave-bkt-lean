module

public import Plaquette.StemShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Connected paths cannot straddle two separated components. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Stem
open Filter Topology Harmonic Seed.Coat Coarse.Choices Polymer Veil Arbor
open scoped Classical
variable {n d D L i : ℕ} {a b r t : ℝ} {x y : Site n} {e f : Bond n}
  {F H : Errors n} {A B S T : Part n} {u v j : Current n}

variable {p q : Mark n} {P Q : Group n}

theorem stay (h : Apart (near n) A B) (hp : p ∈ available D (A ∪ B)) (he : p.1 ∈ A) :
    p ∈ available D A := by
  rw [active,contained] at hp ⊢
  intro i hi
  induction i with
  | zero => exact he
  | succ i ih =>
    refine (mem_union.mp (hp (i+1) hi)).resolve_right ?_
    intro hb
    exact h _ (ih (by omega)) _ hb (next_incident ..)

theorem available_mono (h : A ⊆ B) : available D A ⊆ available D B :=
  fun _ hp => active.mpr ((active.mp hp).trans h)

theorem active_disjoint (h : Disjoint A B) : Disjoint (available D A) (available D B) :=
  disjoint_left.mpr fun p hp hq => disjoint_left.mp h
    (active.mp hp (anchor D p)) (active.mp hq (anchor D p))

theorem active_union (D : ℕ) (h : Apart (near n) A B) :
    available D (A∪B) = available D A ∪ available D B := by
  refine Subset.antisymm ?_ (union_subset (available_mono subset_union_left)
    (available_mono subset_union_right))
  intro p hp
  rcases mem_union.mp (active.mp hp (anchor D p)) with he|he
  · exact mem_union_left _ (stay h hp he)
  rw [union_comm] at hp
  exact mem_union_right _ (stay h.symm hp he)

theorem group_sum {α : Type} [DecidableEq α] {A B : Finset α}
    (h : Disjoint A B) (f : Finset α → ℝ) :
    ∑ s ∈ (A ∪ B).powerset, f s = ∑ s ∈ A.powerset, ∑ t ∈ B.powerset, f (s ∪ t) := by
  induction A using Finset.induction_on generalizing f with
  | empty => simp
  | @insert a A ha ih =>
    have hh := disjoint_insert_left.mp h
    have hn : a ∉ A ∪ B := by simp [ha,hh.1]
    rw [insert_union,sum_powerset_insert hn,sum_powerset_insert ha,
      ih hh.2 f,ih hh.2 (fun s => f (insert a s))]
    simp only [insert_union]

theorem input (D : ℕ) (hf : Inputs F) (t : ℝ) : Inputs (addPaths D F t) := by
  constructor
  · have he : available D (∅ : Part n) = ∅ := by simp [available]
    simp [addPaths,he,shift,hf.1]
  intro A B h u v hu hv
  rw [addPaths,active_union D h,group_sum (active_disjoint h.disjoint),addPaths,addPaths,sum_mul_sum]
  refine sum_congr rfl fun P hp => sum_congr rfl fun Q hq => ?_
  have hd := Disjoint.mono (mem_powerset.mp hp) (mem_powerset.mp hq) (active_disjoint h.disjoint)
  rw [card_union_of_disjoint hd,pow_add,show shift D (P∪Q) = shift D P + shift D Q from sum_union hd,add_add_add_comm,
    hf.2 _ _ h _ _ (move_on hu (mem_powerset.mp hp)) (move_on hv (mem_powerset.mp hq))]
  ring

end Stem
end Plaquette
