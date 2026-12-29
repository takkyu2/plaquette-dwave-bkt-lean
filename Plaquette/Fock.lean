module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.EquivFin

/-! Occupation basis of a finite set of spin orbitals. All matrices act on columns.
The rank of each orbital specifies the order of the wedge factors. -/

@[expose] public section
noncomputable section

open Matrix Finset

namespace Plaquette

abbrev Fock (ι : Type) := Finset ι
abbrev Op (ι : Type) := Matrix (Fock ι) (Fock ι) ℝ
abbrev Sector (ι : Type) (k : Option ℕ) :=
  {s : Fock ι // k = none ∨ k = some s.card}

variable {ι : Type}

def order [Fintype ι] (i : ι) : ℕ := (Fintype.equivFin ι i).val

def signAt (o : ι → ℕ) (i : ι) (s : Fock ι) : ℝ :=
  (-1 : ℝ) ^ (s.filter fun j => o j < o i).card

variable [DecidableEq ι]

def create (o : ι → ℕ) (i : ι) : Op ι := Matrix.of fun s t =>
  if i ∉ t ∧ s = insert i t then signAt o i t else 0

def number (i : ι) : Op ι :=
  diagonal fun s => if i ∈ s then (1 : ℝ) else 0

def block (k : Option ℕ) (A : Op ι) : Matrix (Sector ι k) (Sector ι k) ℝ :=
  A.submatrix Subtype.val Subtype.val

variable [Fintype ι]

def hop (o : ι → ℕ) (i j : ι) : Op ι := create o i * (create o j)ᵀ

def Z (k : Option ℕ) (H : Op ι) (β : ℝ) : ℝ :=
  (NormedSpace.exp ((-β) • block k H)).trace

def thermal (k : Option ℕ) (H : Op ι) (β : ℝ) (A : Op ι) : ℝ :=
  (NormedSpace.exp ((-β) • block k H) * block k A).trace / Z k H β

def valid (ι : Type) [Fintype ι] (k : Option ℕ) : Prop :=
  ∀ m, k = some m → m ≤ Fintype.card ι

/-- False and true denote up and down. The four vertices are numbered counterclockwise
starting at the lower left corner. -/
def singlet (o : ι → ℕ) (v w : Bool → ι) : Op ι :=
  create o (v false) * create o (w true) + create o (w false) * create o (v true)

def D (o : ι → ℕ) (u : Fin 4 → Bool → ι) : Op ι :=
  (1/8 : ℝ) • ∑ i : Fin 4, ((-1 : ℝ)^i.val) • singlet o (u i) (u (i+1))

end Plaquette
