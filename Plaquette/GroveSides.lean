module

public import Plaquette.GroveElement
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Splitting a set of whole pair labels over the two reflected halves. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Matrix Tensor Mirror Filter Topology
open scoped Kronecker Matrix.Norms.Operator
namespace Grove
set_option synthInstance.maxSize 4096

variable {I : Type} [DecidableEq I]

def mount (b : Bool) : I ↪ Bool × I := ⟨fun i => (b,i),fun _ _ h => congrArg Prod.snd h⟩

def collect (s t : Fock I) := s.map (mount false) ∪ t.map (mount true)

omit [DecidableEq I] in
theorem sides_disjoint (s t : Fock I) : Disjoint (s.map (mount false)) (t.map (mount true)) := by
  apply disjoint_left.mpr
  intro i hi hj
  obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hi
  obtain ⟨y,_,h⟩ := Finset.mem_map.mp hj
  have he : true = false := congrArg Prod.fst h
  contradiction

omit [DecidableEq I] in
theorem mount_apply (i : I) (b : Bool) : mount b i = (b,i) := rfl

theorem in_collect (s t : Fock I) (i : I) :
    ((false,i) ∈ collect s t ↔ i ∈ s) ∧ ((true,i) ∈ collect s t ↔ i ∈ t) := by
  simp [collect,Finset.mem_map,mount_apply]

theorem left_collect (s t : Fock I) :
    leftTags Prod.fst (collect s t) = s.map (mount false) := by
  ext ⟨b,i⟩
  rw [leftTags,Finset.mem_filter]
  cases b <;> simp [(in_collect s t i).1,(in_collect s t i).2,Finset.mem_map,mount_apply]

theorem right_collect (s t : Fock I) :
    rightTags Prod.fst (collect s t) = t.map (mount true) := by
  ext ⟨b,i⟩
  rw [rightTags,Finset.mem_filter]
  cases b <;> simp [(in_collect s t i).1,(in_collect s t i).2,Finset.mem_map,mount_apply]

def gather [Fintype I] : Fock I × Fock I ≃ Fock (Bool × I) where
  toFun v := collect v.1 v.2
  invFun u := (univ.filter fun i => (false,i) ∈ u, univ.filter fun i => (true,i) ∈ u)
  left_inv v := by
    rcases v with ⟨s,t⟩
    apply Prod.ext <;> ext i <;> simp [collect,Finset.mem_map,mount_apply]
  right_inv u := by
    ext ⟨b,i⟩
    cases b <;> simp [collect,Finset.mem_map,mount_apply]

end Grove
end Surface
end Plaquette
