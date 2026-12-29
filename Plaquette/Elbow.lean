module

public import Plaquette.StemSeam
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Two signed rays with a common starting point encode every prescribed displacement. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Elbow
open Filter Topology Harmonic Seed.Coat Coarse.Choices Polymer Veil Arbor
open scoped Classical
variable {n d D i : ℕ} {a b r t : ℝ} {x y : Site n} {e f : Bond n}
  {A B S T : Part n} {u v j : Current n}

def pole (p : Stem.Mark n) := if p.2.1 then tip p.1 else p.1.1
def sign (p : Stem.Mark n) := p.2.1 ^^ p.2.2
def stationary (D : ℕ) (p : Stem.Mark n) := if p.2.1 then Stem.back D p else Stem.front D p
def terminal (D : ℕ) (p : Stem.Mark n) := if p.2.1 then Stem.front D p else Stem.back D p
def branch (x : Site n) (i h s : Bool) : Stem.Mark n :=
  ((if h then x-step i else x,i),h,h ^^ s)

theorem root (x : Site n) (i h s : Bool) : pole (branch x i h s) = x := by
  cases h <;> simp [pole,branch,tip]

theorem still (D : ℕ) (p : Stem.Mark n) : stationary D p = pole p := by
  cases h : p.2.1 <;> simp [stationary,pole,Stem.front,Stem.back,h]

theorem tip_eq (D : ℕ) (p : Stem.Mark n) :
    terminal D p = if p.2.1 then (Stem.ray p D).1 else tip (Stem.ray p D) := by
  cases h : p.2.1 <;> simp [terminal,Stem.front,Stem.back,h]

theorem branch_sign (x : Site n) (i h s : Bool) : sign (branch x i h s) = s := by
  cases h <;> simp [sign,branch]

theorem recover (p : Stem.Mark n) : branch (pole p) p.1.2 p.2.1 (sign p) = p := by
  obtain ⟨⟨x,i⟩,h,s⟩ := p
  cases h <;> simp [branch,sign,pole,tip]

theorem reach (D : ℕ) (p : Stem.Mark n) :
    terminal D p - pole p = if p.2.1 then -((D+1) • step p.1.2) else (D+1) • step p.1.2 := by
  rw [← Stem.stretch p D,← still D p]
  cases h : p.2.1 <;> simp [stationary,terminal,h]

structure Form where
  left : ℕ
  right : ℕ
  bend : Bool

def Form.length (l : Form) := (l.left+1)+(l.right+1)
def turn (l : Form) (i : Bool) := if l.bend then !i else i
abbrev Mark (n : ℕ) := Stem.Mark n × Bool
abbrev Group (n : ℕ) := Finset (Mark n)

def other (l : Form) (p : Mark n) : Stem.Mark n :=
  branch (pole p.1) (turn l p.1.1.2) (if l.bend then p.2 else p.1.2.1) (!sign p.1)

def first (l : Form) (p : Mark n) := terminal l.left p.1
def last (l : Form) (p : Mark n) := terminal l.right (other l p)
def jump (l : Form) (p : Mark n) := Stem.jump l.left p.1 + Stem.jump l.right (other l p)
def legs (l : Form) (p : Mark n) := Stem.legs l.left p.1 ∪ Stem.legs l.right (other l p)
abbrev Family (n : ℕ) := Finset (Site n) → Errors n

end Elbow
end Plaquette
