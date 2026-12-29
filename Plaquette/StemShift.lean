module

public import Plaquette.StemRun
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The current carried by the marks is even and supported by at most the total path length many bonds. -/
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

def charge (b : Bool) : ℤ := if b then -2 else 2

def jump (D : ℕ) (p : Mark n) : Current n :=
  ∑ i ∈ range (D+1), Pi.single (ray p i) (charge p.2.2)

def shift (D : ℕ) (P : Group n) := ∑ p ∈ P, jump D p
def used (D : ℕ) (P : Group n) := P.biUnion (legs D)

theorem allowed : P ⊆ available D A ↔ used D P ⊆ A := by
  rw [used,biUnion_subset_iff_forall_subset]
  exact forall_congr' fun _ => forall_congr' fun _ => active

theorem used_bound (D : ℕ) (P : Group n) :
    (used D P).card ≤ (D+1)*P.card := by
  refine card_biUnion_le.trans ((sum_le_sum (fun p _ => touches D p)).trans_eq ?_)
  rw [sum_const,smul_eq_mul,mul_comm]

theorem sum_at {ι : Type} (s : Finset ι) (f : ι → Current n) (e : Bond n) :
    (∑ i ∈ s, f i) e = ∑ i ∈ s, f i e := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi,sum_insert hi,Pi.add_apply,ih]

theorem jump_on (D : ℕ) (p : Mark n) : On (legs D p) (jump D p) := by
  intro e he
  rw [jump,sum_at]
  refine sum_eq_zero fun i hi => ?_
  exact Pi.single_eq_of_ne (fun h => he (mem_image.mpr ⟨i,hi,h.symm⟩)) _

theorem shift_on (D : ℕ) (P : Group n) : On (used D P) (shift D P) := by
  intro e he
  rw [shift,sum_at]
  exact sum_eq_zero fun p hp => jump_on D p e (fun h => he (mem_biUnion.mpr ⟨p,hp,h⟩))

theorem move_on (hu : On A u) (hp : P ⊆ available D A) : On A (u + shift D P) := by
  intro e he
  rw [Pi.add_apply,hu e he,zero_add]
  exact shift_on D P _ (fun h => he (allowed.mp hp h))

theorem jump_even (D : ℕ) (p : Mark n) (e : Bond n) : Even (jump D p e) := by
  rw [jump,sum_at,even_iff_two_dvd]
  refine dvd_sum fun i hi => ?_
  by_cases h : e = ray p i
  · cases p.2.2 <;> simp [h,charge]
  simp [Pi.single_eq_of_ne h]

theorem shift_even (D : ℕ) (P : Group n) (e : Bond n) : Even (shift D P e) := by
  rw [shift,sum_at,even_iff_two_dvd]
  exact dvd_sum fun p _ => even_iff_two_dvd.mp (jump_even D p e)

def addPaths (D : ℕ) (F : Errors n) (t : ℝ) : Errors n :=
  fun A u => ∑ P ∈ (available D A).powerset, t ^ P.card * F A (u + shift D P)

theorem no_paths (D : ℕ) (F : Errors n) : addPaths D F 0 = F := by
  funext A u
  rw [addPaths,sum_eq_single_of_mem ∅ (empty_mem_powerset _)]
  · simp [shift]
  intro P _ hp
  rw [zero_pow (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr hp)),zero_mul]

end Stem
end Plaquette
