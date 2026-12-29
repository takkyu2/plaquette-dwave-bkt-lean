module

public import Plaquette.CompassBudget
public import Plaquette.StarGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module

/-! Apply the spin comparison on each finite periodic grid, in any dimension at least two. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Stellar

open Matrix Tensor Plaquette.Cellar Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
variable {κ I J : Type} [Fintype κ] [DecidableEq κ] [Fintype I] [DecidableEq I]
  [Fintype J] [Nonempty J]

open Crystal
variable {n d : ℕ} [NeZero n]

def nextAxis (n : ℕ) [NeZero n] : Fin n ≃ Fin n := Equiv.addRight 1

theorem nextAxis_ne (hn : 2 ≤ n) (a : Fin n) : a ≠ nextAxis n a := by
  change a ≠ a + 1
  intro e
  have z := add_left_cancel ((add_zero a).trans e)
  have t := congrArg Fin.val z
  simp [Nat.mod_eq_of_lt (show 1 < n by omega)] at t

def axisOf (a : Fin n) (i : Leg) : Fin n × Bool :=
  (if i.1 then nextAxis n a else a,i.2)

theorem axisOf_inj (hn : 2 ≤ n) (a : Fin n) : Function.Injective (axisOf a) := by
  rintro ⟨_|_,s⟩ ⟨_|_,t⟩ <;> simp [axisOf,nextAxis_ne hn a,Ne.symm (nextAxis_ne hn a)]

theorem leg_eq (a : Fin n) (x : Grid n d) (i : Leg) :
    visit (fun j => advance j d) (nextAxis n) a x i = Crystal.lateral x (axisOf a i) := by
  rcases i with ⟨i,_|_⟩ <;> rfl

def compass (hn : 2 ≤ n) (hd : 0 < d) : Compass (Grid n d) (Fin n) where
  T a := advance a d
  r := nextAxis n
  distinct a x := by
    rintro (_|i) (_|j) e <;> simp only [survey,leg_eq] at e
    · rfl
    · exact False.elim (lateral_ne _ _ e)
    · exact False.elim (lateral_ne _ _ e.symm)
    · rw [axisOf_inj hn a (lateral_inj hd x e)]

end Stellar
end Plaquette
