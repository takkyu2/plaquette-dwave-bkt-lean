module

public import Plaquette.SquareProof
import Mathlib.Tactic.Ring

/-! The subdivided seven-site molecular array. The two components of a
diagonal-odd orbital have coefficients +1/√2 and -1/√2. -/

@[expose] public section
noncomputable section

namespace Plaquette.Molecule

abbrev Atom := Fin 4 ⊕ Fin 3
abbrev Orb (r m : ℕ) := Bead r × Copy m × Atom
abbrev FLink := Bool × Bool × Bool
abbrev Channel (m : ℕ) := Copy m × Copy m × FLink
abbrev Inside (r m : ℕ) :=
  (Bead r × Copy m × ((Fin 4 × Bool) ⊕ Bool)) ⊕
  (Bead r × Channel m) ⊕ (Bool × Fin r × Channel m)

def pm (b : Bool) : ℝ := if b then -1 else 1

def endpt (b k : Bool) : Atom :=
  .inl (if k then (if b then 3 else 2) else (if b then 1 else 0))

def B (j : Fin 4) : Bool := decide (j.val % 2 = 1)

def offset (μ α : ℝ) : Atom → ℝ
  | .inl j => pm (B j) * μ
  | .inr k => if k = 2 then 0 else pm (decide (k = 1)) * α

def core (d t : ℝ) (s : Bool) : (Fin 4 × Bool) ⊕ Bool → Link Atom
  | .inl (j,false) => (.inl j,.inr (if B j then 1 else 0),1)
  | .inl (j,true) => (.inl j,.inr 2,t)
  | .inr b => (endpt b false,endpt b true,pm s * pm b * d)

variable {r m : ℕ}

def viaF (w : ℝ) (z z' : Bead r) (a : Channel m) : Link (Orb r m) :=
  let (l,k,b,i,j) := a
  ((z,l,endpt b i),(z',k,endpt b j),w * pm i * pm j / 2)

def M (m : ℕ) : ℝ := 2*((m:ℝ)+1)
def between (r m : ℕ) (g C : ℝ) : ℝ := g * Real.sqrt (((r:ℝ)+1) * C) / M m

def inside (d t g C : ℝ) : Inside r m → Link (Orb r m)
  | .inl (z,a,i) =>
      let (j,k,w) := core d t a.1 i
      ((z,a,j),(z,a,k),w)
  | .inr (.inl (z,e)) =>
      viaF (if order e.1 < order e.2.1 then g / Real.sqrt (M m) else 0) z z e
  | .inr (.inr (a,i,e)) =>
      viaF (between r m g C) (nodeAlong a i.castSucc) (nodeAlong a i.succ) e

/-- The constant 7νg² per molecule is immaterial for every normalized trace. -/
def model (r m : ℕ) (U d μ t α g C ν : ℝ) : Cell (Orb r m) (Inside r m) (Channel m) where
  U := U
  potential := fun p => -U/2 + pm p.2.1.1 * offset μ α p.2.2 - ν*g^2
  inner := inside d t g C
  outer := fun a e => viaF (between r m g C) (wallAlong r a) none e

def corner (r : ℕ) (a : Copy m) (j : Fin 4) : Orb r m := (none,a,.inl j)

theorem card_atom : Fintype.card Atom = 7 := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]

theorem card_orb (r m : ℕ) :
    Fintype.card (Orb r m) = 7 * (2*(m+1)) * (2*r+1) := by
  rw [Fintype.card_prod, card_bead, Fintype.card_prod, card_copy, card_atom]
  ring

theorem pm_abs (b : Bool) : |pm b| = 1 := by cases b <;> simp [pm]

theorem budget_eq (r m : ℕ) (U d μ t α g C ν : ℝ) :
    budget (model r m U d μ t α g C ν) = 8 * (M m)^2 * |between r m g C| := by
  have hw (a : Bool) (e : Channel m) :
      |((model r m U d μ t α g C ν).outer a e).2.2| = |between r m g C| / 2 := by
    rcases e with ⟨l,k,b,i,j⟩
    simp [model, viaF, abs_mul, abs_div, pm_abs]
  have hc : Fintype.card (Channel m) = (2*(m+1))^2 * 8 := by
    rw [Fintype.card_prod, card_copy, Fintype.card_prod, card_copy]
    simp only [FLink, Fintype.card_prod, Fintype.card_bool]
    ring
  simp only [budget, hw, Finset.sum_const, Finset.card_univ, hc, Fintype.card_bool, nsmul_eq_mul]
  unfold M
  push_cast
  ring

end Plaquette.Molecule
