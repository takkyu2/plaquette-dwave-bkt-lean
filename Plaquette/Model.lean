module

public import Plaquette.Fock
public import Plaquette.Torus

/-! A finite periodic motif. Each labelled edge is counted once and carries a real
single-electron hopping. The only interaction is the onsite Hubbard term. -/

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology

namespace Plaquette

abbrev Link (P : Type) := P × P × ℝ

structure Cell (P I E : Type) where
  U : ℝ
  potential : P → ℝ
  inner : I → Link P
  outer : Bool → E → Link P

abbrev Mode (n : ℕ) (P : Type) := Site n × P × Bool

variable {P I E : Type} {n : ℕ} [Fintype P] [DecidableEq P]

def siteTerm (U V : ℝ) (x : Site n) (j : P) : Op (Mode n P) :=
  let u := number (x,j,false)
  let d := number (x,j,true)
  U • (u*d) + V • (u+d)

def move (x y : Site n) (l : Link P) : Op (Mode n P) :=
  (-l.2.2) • ∑ s : Bool, hop order (y,l.2.1,s) (x,l.1,s)

def both {ι : Type} (A : Op ι) : Op ι := A + Aᵀ

variable [Fintype I] [Fintype E] (c : Cell P I E)

def onsite (x : Site n) : Op (Mode n P) :=
  (∑ j, siteTerm c.U (c.potential j) x j) + ∑ i, both (move x x (c.inner i))

def transfer (e : Bond n) : Op (Mode n P) :=
  ∑ j, move e.1 (tip e) (c.outer e.2 j)

def H (n : ℕ) : Op (Mode n P) :=
  (∑ x : Site n, onsite c x) + ∑ e : Bond n, both (transfer c e)

def pair (u : Fin 4 → P) (x : Site n) : Op (Mode n P) :=
  D order (fun i b => (x,u i,b))

def observable (u w : Fin 4 → P) (x y : Site n) : Op (Mode n P) :=
  pair u x * (pair w y)ᵀ

def corr (k : Option ℕ) (β : ℝ) (u w : Fin 4 → P) (x y : Site n) : ℝ :=
  thermal k (H c n) β (observable u w x y)

def budget : ℝ := ∑ a : Bool, ∑ e, |(c.outer a e).2.2|

def eta (β : ℝ) : ℝ := 1 / (32 * (1 + 4 * β * budget c))

def meanAbs (n : ℕ) (k : Option ℕ) (β : ℝ) (u w : Fin 4 → P) (x : Site n) : ℝ :=
  (∑ y : Site n, |corr c k β u w x y|) / (side n : ℝ)^2

end Plaquette
