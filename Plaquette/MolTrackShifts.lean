module

public import Plaquette.MolTrackEnds
public import Plaquette.MolLinePass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Every molecular pair across a small edge occurs once, with a free transitive action. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Plaquette.Cellar

namespace Track
open Plaquette.Track Plaquette.Mol.Cellar Plaquette.Mol.Cellar.Wire Square Beads Harmonic
open Plaquette.Cellar.Wire (RouteMap)
variable {n r m q : ℕ} {a b : Bool} {x y : Site n} {i j : Fin (r+1)}

variable {e f : Bond n} {p t : Leg n r} {u v : Point n r}

variable (hr : 2 ≤ r) {w : Freq (Leg n r)} {z : Current n}

open Crown

def translate (o : Copy m) : Equiv.Perm (Copy m) where
  toFun i := (xor o.1 i.1,o.2 + i.2)
  invFun i := (xor o.1 i.1,-o.2 + i.2)
  left_inv := by rintro ⟨a,b⟩; simp
  right_inv := by rintro ⟨a,b⟩; simp

def allShifts (m : ℕ) : Shifts (Plaquette.Track.Label m) (Copy m) where
  image := translate
  free i := by
    have e : (fun o => translate o i) = (translate i : Copy m → Copy m) := by
      funext o
      exact Prod.ext (Bool.xor_comm ..) (add_comm ..)
    rw [e]
    exact (translate i).injective
  kind := Prod.fst
  cross := by
    rintro ⟨b,k⟩ ⟨a,l⟩
    cases b <;> cases a <;> rfl
  flip := ⟨fun i => (!i.1,i.2),fun i => (!i.1,i.2),fun i => by simp,fun i => by simp⟩
  swap _ := rfl

theorem all_targets {A : Type} [AddCommMonoid A] (f : Copy m → Copy m → A) :
    ∑ o, ∑ i, f i ((allShifts m).image o i) = ∑ i, ∑ j, f i j := by
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  refine Eq.trans ?_ (Equiv.sum_comp (translate i) (f i))
  refine sum_congr rfl fun o _ => congrArg (f i) ?_
  exact Prod.ext (Bool.xor_comm ..) (add_comm ..)

end Track
end Mol
end Plaquette
