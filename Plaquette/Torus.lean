module

/- Adapted from the QXY proofs in formalizations/quantum_bkt (Apache-2.0). -/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Square tori with L = n + 4. -/

@[expose] public section
noncomputable section

namespace Plaquette

abbrev side (n : ℕ) := n + 4
abbrev Coord (n : ℕ) := ZMod (side n)
abbrev Site (n : ℕ) := Coord n × Coord n
abbrev Bond (n : ℕ) := Site n × Bool
abbrev Arc (n : ℕ) := Bond n × Bool
variable {n : ℕ}

def coord (i : Bool) (x : Site n) : Coord n := if i then x.2 else x.1
def step (i : Bool) : Site n := if i then (0, 1) else (1, 0)
def tip (e : Bond n) : Site n := e.1 + step e.2
def src (a : Arc n) : Site n := if a.2 then tip a.1 else a.1.1
def dst (a : Arc n) : Site n := if a.2 then a.1.1 else tip a.1
def cross (i : Bool) (a : Arc n) : ℤ :=
  if a.1.2 = i ∧ (coord i a.1.1).val + 1 = side n then
    if a.2 then -1 else 1
  else 0

def rad (z : Coord n) : ℕ := min z.val (side n - z.val)
def R (x : Site n) : ℕ := max (rad x.1) (rad x.2)

def gradient (f : Site n → ℝ) (a : Arc n) : ℝ := f (dst a) - f (src a)
def energy (f : Site n → ℝ) : ℝ := ∑ a : Arc n, gradient f a ^ 2

end Plaquette
