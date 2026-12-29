module

public import Plaquette.ElbowShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Local copy replacement and factorization across disconnected active sets. -/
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

open Height Seed Coarse
def Local (F : Family n) :=
  ∀ (X Y : Finset (Site n)) (A : Part n), (∀ x, Near (region seats A) 1 x → (x ∈ X ↔ x ∈ Y)) →
    ∀ j, F X A j = F Y A j

theorem restriction (hf : Local F) (h : Apart (near n) A B) (hq : Q ⊆ available l B) :
    F (marks l (P∪Q)) A v = F (marks l P) A v := by
  refine hf _ _ _ (fun x hx => ?_) _
  rw [marks,image_union,mem_union]
  refine or_iff_left ?_
  intro hh
  obtain ⟨q,hq',rfl⟩ := mem_image.mp hh
  exact separate h hx (close_first (hq hq'))

theorem input (l : Form) (hf : ∀ X, Inputs (F X)) (hh : Local F) (t : ℝ) :
    Inputs (addPaths l F t) := by
  constructor
  · have he : available l (∅ : Part n) = ∅ := by simp [available,Stem.available]
    simp [addPaths,he,shift,marks,(hf ∅).1]
  intro A B h u v hu hv
  rw [addPaths,active_union l h,Stem.group_sum (active_disjoint h.disjoint),addPaths,addPaths,sum_mul_sum]
  refine sum_congr rfl fun P hp => sum_congr rfl fun Q hq => ?_
  have hd := Disjoint.mono (mem_powerset.mp hp) (mem_powerset.mp hq) (active_disjoint h.disjoint)
  rw [card_union_of_disjoint hd,pow_add,show shift l (P∪Q) = shift l P + shift l Q from sum_union hd,
    add_add_add_comm,(hf _).2 _ _ h _ _ (move_on hu (mem_powerset.mp hp)) (move_on hv (mem_powerset.mp hq)),
    restriction hh h (mem_powerset.mp hq),union_comm P Q,restriction hh h.symm (mem_powerset.mp hp)]
  ring

theorem reindex {G : Family d} {S : Part d} {v : Current d}
    (φ : Mark d ↪ Mark n) (he : available l A = (available l S).map φ)
    (h : ∀ P ⊆ available l S, F (marks l (P.map φ)) A (u + shift l (P.map φ)) =
      G (marks l P) S (v + shift l P)) :
    addPaths l F t A u = addPaths l G t S v := by
  rw [addPaths,he,Stem.sum_groups,addPaths]
  exact sum_congr rfl fun P hp => by rw [card_map,h _ (mem_powerset.mp hp)]

end Elbow
end Plaquette
