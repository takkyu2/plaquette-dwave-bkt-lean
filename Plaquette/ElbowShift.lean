module

public import Plaquette.ElbowSet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Shift both arms by opposite charges and change the copy at one marked end. -/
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

def shift (l : Form) (P : Group n) := ∑ p ∈ P, jump l p
def used (l : Form) (P : Group n) := P.biUnion (legs l)

theorem allowed : P ⊆ available l A ↔ used l P ⊆ A := by
  rw [used,biUnion_subset_iff_forall_subset]
  exact forall_congr' fun _ => forall_congr' fun _ => present

theorem used_bound (l : Form) (P : Group n) :
    (used l P).card ≤ (l.length)*P.card := by
  refine card_biUnion_le.trans ((sum_le_sum (fun p _ => touches l p)).trans_eq ?_)
  rw [sum_const,smul_eq_mul,mul_comm]


theorem jump_on (l : Form) (p : Mark n) : On (legs l p) (jump l p) := by
  intro e he
  rw [legs,mem_union,not_or] at he
  rw [jump,Pi.add_apply,Stem.jump_on _ _ _ he.1,Stem.jump_on _ _ _ he.2,add_zero]

theorem shift_on (l : Form) (P : Group n) : On (used l P) (shift l P) := by
  intro e he
  rw [shift,Stem.sum_at]
  exact sum_eq_zero fun p hp => jump_on l p e (fun h => he (mem_biUnion.mpr ⟨p,hp,h⟩))

theorem move_on (hu : On A u) (hp : P ⊆ available l A) : On A (u + shift l P) := by
  intro e he
  rw [Pi.add_apply,hu e he,zero_add]
  exact shift_on l P _ (fun h => he (allowed.mp hp h))

theorem jump_even (l : Form) (p : Mark n) (e : Bond n) : Even (jump l p e) :=
  (Stem.jump_even ..).add (Stem.jump_even ..)

theorem shift_even (l : Form) (P : Group n) (e : Bond n) : Even (shift l P e) := by
  rw [shift,Stem.sum_at,even_iff_two_dvd]
  exact dvd_sum fun p _ => even_iff_two_dvd.mp (jump_even l p e)

def marks (l : Form) (P : Group n) := P.image (first l)

def addPaths (l : Form) (F : Family n) (t : ℝ) : Errors n :=
  fun A u => ∑ P ∈ (available l A).powerset, t ^ P.card * F (marks l P) A (u + shift l P)

theorem no_paths (l : Form) (F : Family n) : addPaths l F 0 = F ∅ := by
  funext A u
  rw [addPaths,sum_eq_single_of_mem ∅ (empty_mem_powerset _)]
  · simp [marks,shift]
  intro P _ hp
  rw [zero_pow (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr hp)),zero_mul]

end Elbow
end Plaquette
