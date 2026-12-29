module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Integral row certificate for a five-cell bound. The bits mark the eight-electron levels. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Stellar

abbrev Leg := Bool × Bool
abbrev Hub := Option Leg
abbrev Pin := Hub × Bool
abbrev X := Pin → Bool

def switched (x : X) (a b : Pin) : X := fun p =>
  if p = a then x b else if p = b then x a else x p

def code (x : X) (i : Hub) : ℕ :=
  if x (i,true) then (if x (i,false) then 3 else 2)
  else if x (i,false) then 1 else 0

def score (x : X) (e : Leg) : ℕ :=
  match code x (some e) with
  | 0 => 0
  | 1 => 1
  | 2 => 5
  | _ => 25

def word (x : X) := 101 * code x none + score x (false,false) +
  score x (false,true) + score x (true,false) + score x (true,true)

def digit (b : ℕ) (x : X) := ((b >>> (24 * word x)) % 16777216 + 1 : ℕ)
def witness (b : ℕ) (x : X) := (digit b x : ℤ)

structure Charges (R : Type) where
  a : R
  z : R
  b : R
  q : R
  t : R
  p : R
  k : R
  h : R
  f : R

def scale : ℤ := 4960*10000000000

def inputs (j v w l₀ : ℤ) : Charges ℤ :=
  let r := l₀ * (1000+j)
  let u := l₀ * (v+w)
  ⟨4960*54*100000000 - (831*(r+u) + 4216*r)*10000,
   (831*(r+u) + 2108*u)*10000 - 4960*285*10000000,
   -(2567*1000+381*v)*10000000,
   -(2939*v+381*1000)*10000000,
   -(5047*j+381*w)*10000000,
   -(2939*w+381*j)*10000000,
   -4960*4*100000000,4960*285*10000000,
   4216*(2100*r-400*u+1088000000)-620*831*62*100000-4960*10000000⟩

section
variable {R : Type} [CommRing R]

def spin (x : X) (a : Pin) : R := if x a then 1 else -1

def pair (x : X) (i : Hub) (t : Bool) : R :=
  (if t then (if x (i,false) then 1 else 0) - (if x (i,true) then 1 else 0)
   else (if x (i,false) then 1 else 0) + (if x (i,true) then 1 else 0) - 1)

def move (φ : X → R) (x : X) (a b : Pin) : R :=
  if x a = x b then 0 else φ (switched x a b)

def core (a z : R) (φ : X → R) (x : X) (i : Hub) : R :=
  a * (φ x + move φ x (i,false) (i,true)) + 2*z*pair x i false*pair x i false*φ x

def rim (c : Charges R) (φ : X → R) (x : X) (i : Leg) : R :=
  2*core c.k c.h φ x (some i)
  - 4 * (c.q * pair x none false * pair x (some i) false +
    c.p * pair x none true * pair x (some i) true) * φ x
  + (c.b+c.t) * (move φ x (none,false) (some i,false) + move φ x (none,true) (some i,true))
  + (c.b-c.t) * (move φ x (none,false) (some i,true) + move φ x (none,true) (some i,false))

def row (c : Charges R) (φ : X → R) (x : X) : R :=
  64*c.f*φ x + 8*core c.a c.z φ x none +
  rim c φ x (false,false) + rim c φ x (false,true) +
  rim c φ x (true,false) + rim c φ x (true,true)
end

def loadBits (a b c d e f g h i j : Bool) : X
  | (none,false) => a
  | (none,true) => b
  | (some (false,false),false) => c
  | (some (false,false),true) => d
  | (some (false,true),false) => e
  | (some (false,true),true) => f
  | (some (true,false),false) => g
  | (some (true,false),true) => h
  | (some (true,true),false) => i
  | (some (true,true),true) => j

def twice (f : Bool → Bool) := f false && f true

def ordered (x : X) : Prop :=
  score x (false,false) ≤ score x (false,true) ∧
    score x (false,true) ≤ score x (true,false) ∧
    score x (true,false) ≤ score x (true,true)

instance (x : X) : Decidable (ordered x) := by unfold ordered; infer_instance

def test (c : Charges ℤ) (n : ℕ) : Bool :=
  twice fun a => twice fun b => twice fun d => twice fun e => twice fun f =>
  twice fun g => twice fun h => twice fun i => twice fun j => twice fun k =>
    let x := loadBits a b d e f g h i j k
    decide (ordered x → 0 ≤ row c (witness n) x)

theorem twice_apply {f : Bool → Bool} (h : twice f = true) (a : Bool) : f a = true := by
  cases a
  · exact (Bool.and_eq_true _ _ |>.mp h).1
  · exact (Bool.and_eq_true _ _ |>.mp h).2

theorem test_ordered {c : Charges ℤ} {n : ℕ} (h : test c n = true) (x : X) :
    ordered x → 0 ≤ row c (witness n) x := by
  have eq : x = loadBits (x (none,false)) (x (none,true))
      (x (some (false,false),false)) (x (some (false,false),true))
      (x (some (false,true),false)) (x (some (false,true),true))
      (x (some (true,false),false)) (x (some (true,false),true))
      (x (some (true,true),false)) (x (some (true,true),true)) := by
    funext p
    rcases p with ⟨_ | ⟨a,b⟩,i⟩
    · cases i <;> rfl
    · cases a <;> cases b <;> cases i <;> rfl
  rw [eq]
  apply of_decide_eq_true
  exact twice_apply (twice_apply (twice_apply (twice_apply (twice_apply (twice_apply
    (twice_apply (twice_apply (twice_apply (twice_apply h _) _) _) _) _) _) _) _) _) _

end Stellar
end Plaquette
