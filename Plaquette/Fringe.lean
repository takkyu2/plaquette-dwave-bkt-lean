module

public import Plaquette.CellTest
public import Plaquette.Radius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Three steps bound the range of the corrected double commutator. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Crystal
open Tensor Local Plaquette.Lattice Mirror
set_option synthInstance.maxSize 4096


variable {n d M : ℕ}


namespace Layer
abbrev Direction (n : ℕ) := Option (Fin n × Bool)

def motion (x : Grid n d) : Direction n → Grid n d
  | none => x
  | some (a,false) => step a x
  | some (a,true) => previous a x

def grow (s : Finset (Grid n d)) :=
  (s ×ˢ (univ : Finset (Direction n))).image fun p => motion p.1 p.2

theorem progress {s : Finset (Grid n d)} {x} (h : x ∈ s) (i : Direction n) :
    motion x i ∈ grow s :=
  mem_image.mpr ⟨(x,i),mem_product.mpr ⟨h,mem_univ _⟩,rfl⟩

theorem grow_count (s : Finset (Grid 3 d)) : (grow s).card ≤ s.card * 7 := by
  refine card_image_le.trans ?_
  simp [Direction]

def region (s : Finset (Grid n d)) := s ×ˢ (univ : Finset (Fin 64))

theorem inside {s : Finset (Grid n d)} {x : Piece n d 64} :
    x ∈ region s ↔ x.1 ∈ s := by simp [region]

theorem single (x : Grid n d) : inside64 x = region {x} := by
  ext ⟨y,i⟩; simp only [inside64_iff,inside,mem_singleton]

variable (hd : 0 < d) (hn : 64 + 2*n ≤ 70)

theorem fringe (s : Finset (Grid n d)) :
    (network hd hn).Reaches (region s) (region (grow s)) := by
  refine ⟨fun i hi => inside.mpr (progress (inside.mp hi) none),?_⟩
  intro e he i hi
  rw [Net.in_touch,inside,inside] at he
  rw [Net.at_end] at hi
  change (start e).1 ∈ s ∨ (finish e).1 ∈ s at he
  change i = start e ∨ i = finish e at hi
  rw [inside]
  rcases e with ⟨x,k⟩|⟨a,x,j⟩
  · rcases hi with rfl|rfl <;> exact progress (show x ∈ s from he.elim id id) none
  · change x ∈ s ∨ step a x ∈ s at he
    rcases hi with rfl|rfl <;> rcases he with he|he
    · exact progress he none
    · exact (previous_step a x) ▸ (show previous a (step a x) ∈ grow s from progress he (.some (a,true)))
    · exact progress he (.some (a,false))
    · exact progress he none

def contacts (x : Grid n d) := grow (grow (grow {x}))

theorem contact_count (x : Grid 3 d) : (contacts x).card ≤ 343 := by
  have ha := grow_count {x}
  rw [card_singleton] at ha
  unfold contacts
  have hb := grow_count (grow {x})
  have hc := grow_count (grow (grow {x}))
  omega

theorem distant (g : ℝ) {x y : Grid n d} (h : y ∉ contacts x) :
    lie (localTest hd hn g y) (lie (generator n d 64 g) (localTest hd hn g x)) = 0 := by
  have hs : Disjoint (inside64 y) (region (contacts x)) := by
    rw [single]
    refine disjoint_left.mpr fun z hi hj => ?_
    have he := mem_singleton.mp (inside.mp hi)
    exact h (he ▸ inside.mp hj)
  have ht := Net.probe_separation (fringe hd hn {x}) (fringe hd hn _) (fringe hd hn _) hs g
  have hid (B : Sq (bulk n d)) (r : ℝ) : lie (r • (1:Sq (bulk n d))) B = 0 :=
    lie_eq_zero ((Commute.one_left _).smul_left _)
  rw [network_ham,lie_both,hid,add_zero] at ht
  rw [localTest,localTest,single x,generator,lie_scale,lie_smul,lie_smul,ht,smul_zero,smul_zero]

end Layer

end Crystal
end Plaquette
