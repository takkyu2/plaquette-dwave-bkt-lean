module

public import Plaquette.PetalSign
public import Plaquette.Physical
public import Plaquette.SevenSigned
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases

/-! Point operations exchange the two molecules while preserving spin and the central orbital. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Iris
open Matrix
set_option synthInstance.maxSize 4096
variable {n r m q : ℕ}

namespace Solid
variable {d N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Twin
open Spec.Dimer
open Spec.Crystal (Grid)
open scoped Plaquette.Seven
variable (b : Bool) (u : Index n d) (x : Grid n d)

def sites (b : Bool) : Equiv.Perm (Fin 7) :=
  Seven.exchange.trans (if b then Equiv.swap 0 1 else Equiv.refl _)

def exchange : Equiv.Perm Bool := ⟨Bool.not,Bool.not,Bool.not_not,Bool.not_not⟩
def other (n d : ℕ) : Equiv.Perm (Index n d) := (Equiv.refl _).prodCongr exchange
def across (b : Bool) (n d : ℕ) : Equiv.Perm (Sites n d) :=
  (other n d).prodCongr (Seven.orbital (sites b))

theorem corner (j : Fin 4) :
    sites b (![0,2,1,3] j) = ![0,2,1,3] (action b j) := by
  revert b j
  decide

theorem sends (j : Fin 7) (s : Bool) :
    across b n d (u,slot j s) = (other n d u,slot (sites b j) s) :=
  congrArg (Prod.mk (other n d u)) (Seven.orbital_slot (sites b) j s)

theorem pair (i : Bool) :
    moveBy (across b n d) (dPlus x i) = parity b • dPlus x (!i) := by
  apply dimer (across b n d)
    (fun j s => ((x,i),slot (![0,2,1,3] j) s))
    (fun j s => ((x,!i),slot (![0,2,1,3] j) s)) b
  intro j s
  rw [sends,corner]
  rfl

theorem mean :
    moveBy (across b n d) (Spec.Dimer.observable none x) = parity b • Spec.Dimer.observable none x := by
  simp only [Spec.Dimer.observable,map_smul,map_add,pair,Bool.not_false,Bool.not_true]
  rw [← smul_add,smul_comm,add_comm]

theorem create_at (a : Orb) :
    moveBy (across b n d) (Spec.create Spec.order (u,a)) =
      Spec.create Spec.order (other n d u,Seven.orbital (sites b) a) :=
  creation (across b n d) _

theorem number_at (j : Fin 7) (s : Bool) :
    moveBy (across b n d) (Spec.number (u,slot j s)) =
      Spec.number (other n d u,slot (sites b j) s) := by
  change moveBy (across b n d) (number (u,slot j s)) =
    number (other n d u,slot (sites b j) s)
  rw [occupation,sends]

end Twin
end Solid
end Iris
end Plaquette
