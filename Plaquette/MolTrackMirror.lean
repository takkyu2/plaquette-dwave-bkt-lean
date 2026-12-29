module

public import Plaquette.MolTrackNear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A dual reflection acts on primal vertices with a translated mirror. -/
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

structure Primal (π₀ : Picture n) where
  move : Equiv.Perm (Site n)
  rev : Bond n → Bool
  time : Bool
  sign : ∀ e, direction π₀ e.2 = (time ^^ rev e)
  depart : ∀ e, move e.1 = if rev e then tip (onBond π₀ e) else (onBond π₀ e).1
  toTip : ∀ e, move (tip e) = if rev e then (onBond π₀ e).1 else tip (onBond π₀ e)

def transport (x : Site n) : Primal (frameOnly (Coarse.relocate x)) where
  move := (Coarse.relocate x).site
  rev := fun _ => false
  time := false
  sign := by rintro ⟨y,i⟩;cases i <;> rfl
  depart := fun _ => rfl
  toTip := by
    rintro ⟨y,i⟩
    change y+step i+x = y+x+step i
    abel

def diagonal (n : ℕ) : Primal (frameOnly (exchange n)) where
  move := (exchange n).site
  rev := fun _ => false
  time := true
  sign := by rintro ⟨y,i⟩;cases i <;> rfl
  depart := fun _ => rfl
  toTip := by rintro ⟨y,i⟩; cases i <;> rfl

def eastMirror (n : ℕ) : Equiv.Perm (Site n) where
  toFun x := (1-x.1,x.2)
  invFun x := (1-x.1,x.2)
  left_inv := by intro x; simp
  right_inv := by intro x; simp

def reflected (n : ℕ) : Primal (frameOnly (reverseX n)) where
  move := eastMirror n
  rev e := !e.2
  time := true
  sign := by rintro ⟨y,i⟩;cases i <;> rfl
  depart := by
    rintro ⟨⟨x,y⟩,i⟩
    cases i <;> simp [eastMirror,tip,onBond,pivot,frameOnly,reverseX,step]
    abel
  toTip := by
    rintro ⟨⟨x,y⟩,i⟩
    cases i <;> simp [eastMirror,tip,onBond,pivot,frameOnly,reverseX,step]

def backward (n : ℕ) : Primal (reverseAll n) where
  move := Equiv.refl _
  rev := fun _ => false
  time := true
  sign := by rintro ⟨y,i⟩;cases i <;> rfl
  depart := fun _ => rfl
  toTip := fun _ => rfl

end Track
end Mol
end Plaquette
