module

public import Plaquette.CellPanel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The sum of the diagonal tensor units is the joint low projection. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Cellar
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology
open scoped Matrix.Norms.L2Operator
variable {ι κ α : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable {J : Type} [Fintype J] [DecidableEq J]
open scoped Kronecker

def flag (S : Finset (Tag J)) (i : Tag J) : Sq Bool :=
  single (decide (i ∈ S)) (decide (i ∈ S)) 1

def deckSet (J : Type) [Fintype J] [DecidableEq J] : Finset (Tag J) ≃ Deck J where
  toFun S := (fun i => decide ((false,i) ∈ S),fun i => decide ((true,i) ∈ S))
  invFun x := univ.filter fun i => bit x i
  left_inv S := by
    ext ⟨b,i⟩
    cases b <;> simp [bit]
  right_inv x := by
    apply Prod.ext <;> funext i <;> simp [bit]

theorem flag_eq (S : Finset (Tag J)) :
    flag S = Panel.token (deckSet J S) (deckSet J S) := by
  funext ⟨b,i⟩
  cases b <;> rfl

omit [Fintype J] in
theorem flag_pair (i : Tag J) (S : Finset (Tag J)) (hi : i ∉ S) :
    flag S i + flag (insert i S) i = 1 := by
  simp only [flag,hi,decide_false,mem_insert_self,decide_true]
  ext x y
  cases x <;> cases y <;> simp

namespace Panel
variable (P : Panel J κ)

def gate (i : Tag J) := (P.cell i).P

omit [Fintype J] [DecidableEq J] in
theorem gate_sep (D : Finset (Tag J)) : Separate D P.gate :=
  fun _ _ _ _ h => P.apart h _ _

omit [Fintype J] in
theorem flags (D : Finset (Tag J)) :
    ∑ S ∈ D.powerset, pack D (fun i => (P.cell i).op (flag S i)) = pack D P.gate := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert i D hi ih =>
    rw [sum_powerset_insert hi,(P.gate_sep _).insert_head hi,← ih,Finset.mul_sum,
      ← sum_add_distrib]
    refine sum_congr rfl fun S hs => ?_
    have ht : i ∉ S := fun h => hi (mem_powerset.mp hs h)
    have he : pack D (fun j => (P.cell j).op (flag (insert i S) j)) =
        pack D (fun j => (P.cell j).op (flag S j)) := by
      refine pack_congr fun j hj => ?_
      have hn : j ≠ i := by rintro rfl;contradiction
      simp [flag,hn]
    rw [(P.split (flag S) _).insert_head hi,(P.split (flag (insert i S)) _).insert_head hi,
      he,← add_mul,← map_add,flag_pair _ _ ht]
    rfl

def full := P.table.corner

theorem full_P : P.full.P = pack univ P.gate := by
  rw [full,Units.P_eq,← P.flags,powerset_univ]
  refine (Fintype.sum_equiv (deckSet J) _ _ fun S => ?_).symm
  rw [flag_eq]
  rfl

end Panel

end Cellar
end Plaquette
