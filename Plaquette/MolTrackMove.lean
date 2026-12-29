module

public import Plaquette.MolTrackMirror
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Lift primal symmetries to all the segments and all the intermediate vertices. -/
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

open Coarse Seed.Pool Seed.Coat Polymer
variable {π₀ : Picture n}

namespace Primal
variable (T : Primal π₀)

def redirect (b : Bool) (i : Fin r) := if b then i.rev else i

@[simp] theorem back_redirect (b : Bool) (i : Fin r) :
    redirect b (redirect b i) = i := by cases b <;> simp [redirect,Fin.rev_rev]

def path (r : ℕ) : Equiv.Perm (Leg n r) where
  toFun p := (onBond π₀ p.1,redirect (T.rev p.1) p.2)
  invFun p :=
    let e := (onBond π₀).symm p.1
    (e,redirect (T.rev e) p.2)
  left_inv p := by simp
  right_inv p := by simp

def points (r : ℕ) : Point n r → Point n r
  | (x,none) => joint r (T.move x)
  | (x,some (b,i)) => middle (onBond π₀ (x,b)) (redirect (T.rev (x,b)) i)

def pull (r : ℕ) : Point n r → Point n r
  | (x,none) => joint r (T.move.symm x)
  | (x,some (b,i)) =>
    let e := (onBond π₀).symm (x,b)
    middle e (redirect (T.rev e) i)

theorem at_joint (x : Site n) : T.points r (joint r x) = joint r (T.move x) := rfl
theorem at_middle (e : Bond n) (i : Fin r) :
    T.points r (middle e i) = middle (onBond π₀ e) (redirect (T.rev e) i) := rfl

theorem from_joint (x : Site n) : T.pull r (joint r x) = joint r (T.move.symm x) := rfl
theorem from_middle (e : Bond n) (i : Fin r) :
    T.pull r (middle e i) = middle ((onBond π₀).symm e)
      (redirect (T.rev ((onBond π₀).symm e)) i) := rfl

def vertex (r : ℕ) : Equiv.Perm (Point n r) where
  toFun := T.points r
  invFun := T.pull r
  left_inv v := by
    rcases point_cases v with ⟨x,rfl⟩|⟨e,k,rfl⟩
    · simp [at_joint,from_joint]
    simp [at_middle,from_middle]
  right_inv v := by
    rcases point_cases v with ⟨x,rfl⟩|⟨e,k,rfl⟩
    · simp [at_joint,from_joint]
    simp [at_middle,from_middle]

end Primal

end Track
end Mol
end Plaquette
