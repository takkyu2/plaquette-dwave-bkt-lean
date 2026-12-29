module

public import Plaquette.ElbowSpin
public import Plaquette.ElbowSplit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Transport the auxiliary polynomial and its label set, including current reversal. -/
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

open Seed.Pool
variable {π : Coarse.Picture n} (g : Track.Primal π)

theorem spin_active (l : Form) (A : Part n) :
    available l (carry π A) = (available l A).map (spin g l) := by
  ext p
  obtain ⟨p,rfl⟩ := Finite.surjective_of_injective (spin g l).injective p
  rw [Finset.mem_map',active,active,spin_other,Stem.spin_active g,Stem.spin_active g]
  change (Stem.spin g p.1 ∈ _ ∧ _) ↔ _
  rw [Finset.mem_map',Finset.mem_map']

theorem spin_jump (l : Form) (p : Mark n) :
    jump l (spin g l p) = rotate π (jump l p) := by
  rw [jump,jump,spin_other,rotate_add,Stem.spin_jump g,
    show (spin g l p).1 = Stem.spin g p.1 from rfl,Stem.spin_jump g]

theorem spin_shift (l : Form) (P : Group n) :
    shift l (P.map (spin g l)) = rotate π (shift l P) := by
  rw [shift,shift,sum_map,Stem.rotate_sum]
  exact sum_congr rfl fun p _ => spin_jump g l p

theorem spin_marks (l : Form) (P : Group n) :
    marks l (P.map (spin g l)) = (marks l P).image g.move := by
  ext x
  simp only [marks,mem_image,Finset.mem_map]
  constructor
  · rintro ⟨p,⟨q,hq,rfl⟩,rfl⟩
    exact ⟨first l q,⟨q,hq,rfl⟩,(spin_terminal g ..).symm⟩
  rintro ⟨_,⟨q,hq,rfl⟩,rfl⟩
  exact ⟨_,⟨q,hq,rfl⟩,spin_terminal g ..⟩

def Covariant (F : Family n) :=
  ∀ {π : Coarse.Picture n} (g : Track.Primal π) (X : Finset (Site n)) (A : Part n) (u : Current n),
    On A u → F (X.image g.move) (carry π A) (rotate π u) = F X A u

include g in
theorem passes (l : Form) (t : ℝ) (hf : Covariant F) :
    Cable.Rigid (addPaths l F t) π := by
  intro A u hu
  refine reindex (spin g l) (spin_active g l A) ?_
  intro P hp
  rw [spin_shift,spin_marks,← rotate_add,hf g _ _ _ (move_on hu hp)]

theorem symmetric (l : Form) (t : ℝ) (hf : Covariant F) :
    Cable.Symmetric (addPaths l F t) :=
  ⟨fun x => passes (Track.transport x) l t hf,passes (Track.diagonal n) l t hf,
    passes (Track.reflected n) l t hf,passes (Track.backward n) l t hf⟩

theorem even (l : Form) (t : ℝ) (h : ∀ X, Angular.EvenAt (F X)) :
    Angular.EvenAt (addPaths l F t) := by
  intro A u
  have he := spin_active (Track.backward n) l A
  rw [Stem.backward_set] at he
  refine reindex _ he ?_
  intro P _
  rw [spin_shift,spin_marks,Stem.backward_current,← neg_add,h]
  change F ((marks l P).image id) _ _ = _
  rw [image_id]

end Elbow
end Plaquette
