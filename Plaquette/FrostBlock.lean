module

public import Plaquette.FrostGrid
public import Plaquette.CutLight
public import Plaquette.TideAssembly
public import Plaquette.TidePlace
import Mathlib.Tactic.Ring

/-! Labels and block translations for the two-molecule probe. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Mol.Dimer.Fold.Frost
open Matrix Tensor Plaquette.Lattice Surface Crystal Mirror Surface.Bins Mol.Optic
open scoped Plaquette.Seven Kronecker Matrix.Norms.L2Operator
set_option synthInstance.maxSize 4096
variable {n d R K N m : ℕ} {g β δ : ℝ} {X ι κ : Type}
    [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

abbrev Panel (N m : ℕ) := Fin N × Profile m

def move (K m : ℕ) (s : Fin R) : Panel K m ↪ Panel (R*K) m where
  toFun i := (Tide.place s i.1,i.2)
  inj' := by
    rintro ⟨u,j⟩ ⟨v,h⟩ he
    simpa [Tide.place_iff] using he

theorem separate (K m : ℕ) (s t : Fin R) (hst : s ≠ t) (i j : Panel K m) :
    move K m s i ≠ move K m t j := by
  intro h
  exact hst ((Tide.place_iff s t i.1 j.1).mp (congrArg Prod.fst h)).1

def switch (i : Panel N m) : Panel N m := (i.1,!i.2.1,i.2.2)

theorem invol : Function.Involutive (switch (m:=m) (N:=N)) := by
  rintro ⟨j,q,k,a⟩; simp [switch]

def unitCharge (i : Panel N m) := -Mol.polarity i.2.1

def sign (b q : Bool) : ℝ := if b then -1 else Mol.polarity q
def probe (l : Levels) (δ : ℝ) (K m : ℕ) : Rose.Pair (Panel K m) := fun b i =>
  sign b i.2.1 * mult l δ i.2.2.2 / K

theorem flip (l : Levels) (δ : ℝ) (K m : ℕ) : Rose.Flip switch (probe l δ K m) := by
  constructor <;> rintro ⟨j,q,k,a⟩ <;> cases q <;> simp [switch,probe,sign,Mol.polarity,div_eq_mul_inv]

theorem charged (l : Levels) (δ : ℝ) (s : Fin R) (b : Bool) (i : Panel K m) :
    probe l δ K m (!b) i = unitCharge (move K m s i) * probe l δ K m b i := by
  rcases i with ⟨j,q,k,a⟩
  cases b <;> cases q <;> simp [probe,move,unitCharge,sign,Mol.polarity,div_eq_mul_inv]

end Mol.Dimer.Fold.Frost
end Plaquette
