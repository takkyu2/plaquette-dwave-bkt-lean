module

public import Plaquette.TideClock
public import Plaquette.FourFits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Canonical two-pair matrices, independent of the order of the global labels. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Matrix Tensor Mirror Filter Topology NormedSpace
open scoped Kronecker Matrix.Norms.Operator
namespace Tide
set_option synthInstance.maxSize 4096

variable {I J κ α γ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype κ] [DecidableEq κ]

open Grove
variable {H : α → Sq κ} {l : List α} {F : I → Duo κ α}

def pair (H : α → Sq κ) (l : List α) (A B : Duo κ α) := jets H Fin.val (four A B) l univ

def group : Bool × Bool ↪ Fin 4 where
  toFun i := slotOf i.1 i.2
  inj' := by
    rintro ⟨b,c⟩ ⟨x,y⟩
    cases b <;> cases c <;> cases x <;> cases y <;> decide

theorem group_order : Fin.val ∘ group = rank Bool.toNat := by
  funext ⟨b,c⟩; cases b <;> cases c <;> rfl

theorem group_all : (Grove.both (univ : Fock Bool)).map group = univ := by decide

theorem b_inj : Function.Injective Bool.toNat := by
  intro i j
  cases i <;> cases j <;> decide

variable [Nonempty κ]

theorem pair_bool (H : α → Sq κ) (l : List α) (D : Bool → Duo κ α) :
    packet H l D univ = pair H l (D false) (D true) := by
  have he := congrFun (pull_jets group (rank_inj order_injective) Fin.val_injective H
    (four (D false) (D true)) l) (Grove.both univ)
  have hh : four (D false) (D true) ∘ group = duo D := by
    funext ⟨b,c⟩
    cases b <;> cases c <;> rfl
  rw [pull_eq,group_order,both_sign order_injective b_inj,one_smul,group_all,hh] at he
  exact he.symm

theorem pair_value (H : α → Sq κ) (l : List α) (F : I → Duo κ α) {i j : I} (hi : i ≠ j) :
    packet H l F {i,j} = pair H l (F i) (F j) := by
  let e : Bool ↪ I := ⟨fun b => if b then j else i,by
    intro b c; cases b <;> cases c <;> simp [hi,hi.symm]⟩
  have he : (univ : Fock Bool).map e = {i,j} := by
    ext x
    simp [show e false = i from rfl,show e true = j from rfl,or_comm]
  rw [← he,packet_map,pair_bool]; rfl

end Tide
end Surface
end Plaquette
