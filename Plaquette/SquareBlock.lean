module

public import Plaquette.TideAssembly
public import Plaquette.TidePlace
public import Plaquette.FoldWeight
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Square source coefficients, their charges and their time slots. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Surface
open Matrix Tensor Mirror Filter Topology NormedSpace
open scoped Kronecker Matrix.Norms.Operator
namespace SquareBlock
open Crystal Local Plaquette.Lattice
set_option synthInstance.maxSize 4096
variable {n d M m R N : ℕ} {g β : ℝ} {X ι : Type} [Fintype X] [DecidableEq X]
    [Fintype ι] [DecidableEq ι]

abbrev Label (M N : ℕ) := Fin M × Fin N × Bool × Bool

def move (M m : ℕ) (s : Fin R) : Label M m ↪ Label M (R*m) where
  toFun i := (i.1,Tide.place s i.2.1,i.2.2)
  inj' := by
    rintro ⟨u,j,k⟩ ⟨v,h,l⟩ he
    simpa [Tide.place_iff] using he

theorem separate (M m : ℕ) (s t : Fin R) (hst : s ≠ t) (i j : Label M m) :
    move M m s i ≠ move M m t j := by
  intro h
  exact hst ((Tide.place_iff s t i.2.1 j.2.1).mp (congrArg (fun x => x.2.1) h)).1

def switch (i : Label M N) : Label M N := (i.1,i.2.1,!i.2.2.1,i.2.2.2)

theorem invol : Function.Involutive (switch (M:=M) (N:=N)) := by
  rintro ⟨x,j,q,k⟩; simp [switch]

def unitCharge (i : Label M N) := -Local.polarity i.2.2.1

def probe (M m : ℕ) : Rose.Pair (Label M m) := fun b i =>
  (if b then -1 else Local.polarity i.2.2.1) / gain M m

theorem flip (M m : ℕ) : Rose.Flip switch (probe M m) := by
  constructor <;> rintro ⟨x,j,q,k⟩ <;> cases q <;> simp [switch,probe,Local.polarity,div_eq_mul_inv]

theorem charged (M m : ℕ) (s : Fin R) (b : Bool) (i : Label M m) :
    probe M m (!b) i = unitCharge (move M m s i) * probe M m b i := by
  rcases i with ⟨x,j,q,k⟩
  cases b <;> cases q <;> simp [probe,move,unitCharge,Local.polarity,div_eq_mul_inv]

end SquareBlock
end Surface
end Plaquette
