module

public import Plaquette.SquareProof
public import Plaquette.Racks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The actual subdivisions of both positive directions of the square torus. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Track
open Cellar Wire Square Beads Harmonic
variable {n r m q : ℕ} {a b : Bool} {x y : Site n} {i j : Fin (r+1)}

abbrev Point (n r : ℕ) := Site n × Bead r
abbrev Leg (n r : ℕ) := Bond n × Fin (r+1)
abbrev Label (m : ℕ) := ZMod (m+1)
abbrev ShiftSet (q : ℕ) := Bool × Fin q
def joint (r : ℕ) (x : Site n) : Point n r := (x,none)
def middle (e : Bond n) (k : Fin r) : Point n r := (e.1,some (e.2,k))
def start (p : Leg n r) : Point n r := (p.1.1,nodeAlong p.1.2 p.2)
def finish (p : Leg n r) : Point n r :=
  Fin.lastCases (joint r (tip p.1)) (fun k => middle p.1 k) p.2

variable {e f : Bond n} {p t : Leg n r} {u v : Point n r}
@[simp] theorem start_first (e : Bond n) : start (e,(0:Fin (r+1))) = joint r e.1 := by
  simp [start,joint,nodeAlong]
@[simp] theorem start_next (e : Bond n) (k : Fin r) : start (e,k.succ) = middle e k := by
  simp [start,middle,nodeAlong]
@[simp] theorem finish_last (e : Bond n) : finish (e,Fin.last r) = joint r (tip e) := by
  simp [finish]
@[simp] theorem finish_next (e : Bond n) (k : Fin r) :
    finish (e,k.castSucc) = middle e k := by simp [finish]

@[simp] theorem joint_inj : joint r x = joint r y ↔ x=y := by simp [joint]
@[simp] theorem middle_inj {i j : Fin r} :
    middle e i = middle f j ↔ e = f ∧ i = j := by
  rcases e with ⟨x,a⟩
  rcases f with ⟨y,b⟩
  simp [middle,and_assoc]
@[simp] theorem joint_ne_middle (x : Site n) (e : Bond n) (k : Fin r) :
    joint r x ≠ middle e k := by simp [joint,middle]
@[simp] theorem middle_ne_joint (x : Site n) (e : Bond n) (k : Fin r) :
    middle e k ≠ joint r x := (joint_ne_middle x e k).symm

def level (v : Point n r) : ℕ := v.2.elim 0 fun b => b.2.val+1

@[simp] theorem start_level (p : Leg n r) : level (start p) = p.2.val := by
  rcases p with ⟨e,i⟩
  cases i using Fin.cases with
  | zero => rw [start_first];rfl
  | succ k => rw [start_next];rfl

theorem finish_level (p : Leg n r) :
    level (finish p) = if p.2.val = r then 0 else p.2.val+1 := by
  rcases p with ⟨e,i⟩
  cases i using Fin.lastCases with
  | last => simp [level,joint]
  | cast k => simp [level,middle,k.isLt.ne]

end Track
end Plaquette
