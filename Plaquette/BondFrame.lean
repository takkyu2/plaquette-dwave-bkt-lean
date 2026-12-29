module

public import Plaquette.PoolTour
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Induced action of a signed frame of dual faces on the primal bonds, with the change of anchor under reversal. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seed
open scoped Classical
open Matrix Finset Test Polymer Coarse
open Height hiding flat
variable {n j k : ℕ} {X Y : Label n} {o x y : Site n} {s h b p q r : ℝ}
    {I J : Flow n} {ψ φ : Face n} {m : Site n → ℤ}

open Coarse.Choices
variable {α β : Type} {a z : ℝ} {U : Finset ℤ} {T : ℝ → ℝ}
  {S : Set ℝ} {i : ℕ} {l : Bool} {π₀ : Picture n}

namespace Pool
variable {F F' : Pool n α} {G G' : Pool n β}

variable {u v : Bond n} {w : Word n} {c : Bool}

variable (p₀ : Picture n)

def pivot (u : Bond n) : Site n := if p₀.rev (!u.2) then u.1-step (!u.2) else u.1

def onBond : Equiv.Perm (Bond n) where
  toFun u := (p₀.site (pivot p₀ u),p₀.dir u.2)
  invFun u :=
    let i := p₀.dir.symm u.2
    (if p₀.rev (!i) then p₀.site.symm u.1 + step (!i) else p₀.site.symm u.1,i)
  left_inv := by
    rintro ⟨x,i⟩
    cases h : p₀.rev (!i) <;> simp [pivot,h]
  right_inv := by
    rintro ⟨x,i⟩
    cases h : p₀.rev (!(p₀.dir.symm i)) <;> simp [pivot,h]

theorem not_dir (i : Bool) : p₀.dir (!i) = !(p₀.dir i) := by
  have h : p₀.dir (!i) ≠ p₀.dir i := p₀.dir.injective.ne (by cases i <;> decide)
  cases h₁ : p₀.dir i <;> cases h₂ : p₀.dir (!i) <;> simp_all

theorem on_head (u : Bond n) :
    (onBond p₀ u).1 =
      if p₀.rev (!u.2) then p₀.site (u.1-step (!u.2)) else p₀.site u.1 := by
  simp [onBond,pivot,apply_ite p₀.site]

theorem on_tail (u : Bond n) :
    (onBond p₀ u).1 - step (!(onBond p₀ u).2) =
      if p₀.rev (!u.2) then p₀.site u.1 else p₀.site (u.1-step (!u.2)) := by
  rw [on_head,show (onBond p₀ u).2 = p₀.dir u.2 from rfl,p₀.backward,not_dir]
  cases p₀.rev (!u.2) <;> simp [signed]

theorem on_seats (u : Bond n) : seats (onBond p₀ u) = p₀.label (seats u) := by
  rw [seats,seats,on_tail,on_head]
  change _ = ({u.1,u.1-step (!u.2)} : Label n).map p₀.site.toEmbedding
  cases p₀.rev (!u.2) <;> simp [pair_comm]

def direction (i : Bool) := p₀.flip ^^ (i ^^ p₀.dir i) ^^ p₀.rev (!i)

def whirl (I : Flow n) (v : Bond n) := signed (direction p₀ v.2) (I v.2 v.1)
def turn (I : Flow n) : Flow n := fun i x => whirl p₀ I ((onBond p₀).symm (x,i))

theorem turn_on (I : Flow n) (u : Bond n) :
    turn p₀ I (onBond p₀ u).2 (onBond p₀ u).1 = signed (direction p₀ u.2) (I u.2 u.1) := by
  rw [turn,Prod.mk.eta,Equiv.symm_apply_apply];rfl

end Pool

end Seed
end Plaquette
