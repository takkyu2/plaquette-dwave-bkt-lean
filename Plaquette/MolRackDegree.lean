module

public import Plaquette.MolRacks
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! An incidence bound depending on the microscopic cell and shift set, uniformly in the graph. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Plaquette.Cellar
open Plaquette.Cellar.Wire

namespace Cellar.Wire
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology Plaquette.Mol.Cellar.Duo Beads
open scoped Matrix.Norms.L2Operator
variable {V E O J κ : Type} [DecidableEq V] [DecidableEq E] [DecidableEq O] [DecidableEq J]
  [Fintype J] [Fintype κ] [DecidableEq κ]
  {l : Levels} {d U γ β g r a b lam R : ℝ} {M : V → Tag J → Rep κ} {h : Family M}
  {A T : Finset V} {D I : Finset E} {v u : V} {e f : E} {z : E → ℂ} {w : V → ℂ}

variable (G : RouteMap V E) (S : Shifts J O)

variable [Fintype O]
def load (J O : Type) [Fintype J] [Fintype O] :=
  Fintype.card (Edge J) + 4 * Fintype.card (O × Tag J)

omit [DecidableEq O] [DecidableEq E] [DecidableEq J] in
theorem count_hits {α : Type} (s : Finset α) (B : α → Finset V) (v : V) :
    (∑ i : ↥s, if v ∈ B i then 1 else 0) = (Beads.incident s B v).card := by
  rw [Beads.incident,card_filter]
  exact sum_attach s (fun i => if v ∈ B i then 1 else 0)

omit [DecidableEq O] [DecidableEq E] [DecidableEq J] in
theorem count_one (A : Finset V) (v : V) :
    (∑ i : ↥A, if v ∈ ({i.val}:Finset V) then 1 else 0) ≤ 1 := by
  rw [count_hits A (fun i => {i})]
  refine (card_le_card (t:={v}) ?_).trans (by simp)
  intro i hi
  exact mem_singleton.mpr (mem_singleton.mp (mem_incident.mp hi).2).symm

omit [DecidableEq E] [DecidableEq O] [DecidableEq J] in
theorem hits_degree (A : Finset V) (D : Finset E) (v : V) :
    (Beads.incident (univ : Finset (Hinge A D J O)) (contacts G A D) v).card ≤ load J O := by
  have h₁ := Nat.mul_le_mul_right (Fintype.card (Edge J)) (count_one A v)
  rw [one_mul] at h₁
  have h₂ := Nat.mul_le_mul_right (Fintype.card (O × Tag J)) (G.degree D v)
  change (Beads.incident D G.ends v).card * _ ≤ _ at h₂
  rw [← count_hits] at h₂
  rw [Beads.incident,card_filter,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine Nat.add_le_add (le_trans (le_of_eq ?_) h₁) (le_trans (le_of_eq ?_) h₂)
  all_goals
    rw [sum_mul]
    apply sum_congr rfl
    intro v _
    rw [mul_comm,← smul_eq_mul,← card_univ,← sum_const]
    refine sum_congr rfl fun _ _ => ?_
    simp [contacts]
  split <;> simp_all

end Cellar.Wire
end Mol
end Plaquette
