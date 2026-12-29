module

public import Plaquette.Model
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Option
public import Mathlib.Analysis.Real.Sqrt

/-! Subdivided four-site square array. One coarse site owns the intermediate
vertices on its two outgoing lines. Indices r,m,q mean N = r+1, M = 2(m+1), Q = 2q. -/

@[expose] public section
noncomputable section

namespace Plaquette

abbrev Bead (r : ℕ) := Option (Bool × Fin r)
abbrev Copy (m : ℕ) := Bool × ZMod (m+1)

def nodeAlong {r : ℕ} (a : Bool) : Fin (r+1) → Bead r :=
  Fin.cases none (fun i => some (a,i))

def wallAlong (r : ℕ) (a : Bool) : Bead r := nodeAlong a (Fin.last r)

namespace Square

abbrev Orb (r m : ℕ) := Bead r × Copy m × Fin 4
abbrev Channel (m q : ℕ) := Copy m × Bool × Fin q × Fin 4
abbrev Inside (r m q : ℕ) :=
  (Bead r × Copy m × (Fin 4 ⊕ Fin 2)) ⊕
  (Bead r × ZMod (m+1) × ZMod (m+1) × Fin 4) ⊕ (Bool × Fin r × Channel m q)

variable {r m q : ℕ}

def face (d : ℝ) (z : Bead r) (a : Copy m) : Fin 4 ⊕ Fin 2 → Link (Orb r m)
  | .inl j => ((z,a,j), (z,a,j+1), 1)
  | .inr j => ((z,a,⟨j.val, by omega⟩), (z,a,⟨j.val+2, by omega⟩), d)

def offset (m : ℕ) (s : Bool) (i : Fin q) : ZMod (m+1) :=
  if s then ((i.val+1 : ℕ) : ZMod (m+1)) else -((i.val+1 : ℕ) : ZMod (m+1))

def mate (a : Copy m) (s : Bool) (i : Fin q) : Copy m :=
  (!a.1, a.2 + offset m s i)

def wire (t : ℝ) (z z' : Bead r) (e : Channel m q) : Link (Orb r m) :=
  let (a,s,i,j) := e
  ((z,a,j), (z',mate a s i,j), t)

def weak (m : ℕ) (g : ℝ) : ℝ := g * Real.sqrt (1 / ((m:ℝ)+1))

def inside (d g lam : ℝ) : Inside r m q → Link (Orb r m)
  | .inl (z,a,j) => face d z a j
  | .inr (.inl (z,i,j,v)) => ((z,(false,i),v), (z,(true,j),v), weak m g)
  | .inr (.inr (a,i,e)) => wire (lam * weak m g)
      (nodeAlong a i.castSucc) (nodeAlong a i.succ) e

def model (r m q : ℕ) (U d g lam μ : ℝ) : Cell (Orb r m) (Inside r m q) (Channel m q) where
  U := U
  potential := fun _ => -μ
  inner := inside d g lam
  outer := fun a e => wire (lam * weak m g) (wallAlong r a) none e

def corner (r : ℕ) (a : Copy m) (j : Fin 4) : Orb r m := (none,a,j)

def color (x : Orb r m) : Bool := xor x.2.1.1 (decide (x.2.2.val % 2 = 1))

end Square
end Plaquette
