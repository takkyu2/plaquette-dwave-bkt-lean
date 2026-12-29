module

public import Plaquette.TagMatrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! The two possible chronological orders of two pairs give the same sign. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Surface
open Tensor Mirror
open scoped Kronecker Matrix.Norms.Operator
open Plaquette.Lattice Plaquette.Lattice.Time
open NormedSpace Filter Topology


variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [DecidableEq ι] [Fintype ι]

variable {α : Type} [Nonempty κ]


def slotOf (b : Bool) : Bool ↪ Fin 4 where
  toFun := if b then (fun c => if c then 3 else 2) else (fun c => if c then 1 else 0)
  inj' := by cases b <;> intro i j <;> cases i <;> cases j <;> decide

def zone (b : Bool) := if b then back else front

theorem slots_all (b : Bool) :
    prefixTags (slotOf b) (zone (!b)) univ = univ := by cases b <;> decide
theorem slots_single (b : Bool) :
    prefixTags (slotOf b) ∅ univ = zone b := by cases b <;> decide
theorem slot_in (b : Bool) (i : Bool) : slotOf b i ∈ zone b := by
  cases b <;> cases i <;> decide
theorem slot_for (b : Bool) (i : Fin 4) (hi : i ∈ zone b) :
    ∃ j, slotOf b j = i := by
  have hh : ∀ b, ∀ i ∈ zone b, ∃ j, slotOf b j = i := by decide
  exact hh b i hi

theorem even_flip (m : ℕ) : (-1:ℝ)^m = (-1:ℝ)^(m%2) := by
  conv_lhs => rw [← Nat.mod_add_div m 2,pow_add,pow_mul]
  norm_num

theorem slots_fit (b c : Bool) :
    Fits Fin.val (slotOf b) (if c then zone (!b) else ∅) := by
  constructor
  · cases b <;> cases c <;> decide
  have he : ∀ b c : Bool, ∀ s : Fock Bool, ∀ i ∈ s,
      ((prefixTags (slotOf b) (if c then zone (!b) else ∅) s).filter
        (fun j => j.val < (slotOf b i).val)).card % 2 =
        (s.filter fun j => j.toNat < i.toNat).card % 2 := by decide +kernel
  intro s i hi
  rw [signAt,signAt,even_flip,he b c s i hi,← even_flip]

theorem fits_with (b : Bool) : Fits Fin.val (slotOf b) (zone (!b)) := slots_fit b true
theorem fits_empty (b : Bool) : Fits Fin.val (slotOf b) ∅ := slots_fit b false

omit [Fintype κ] [DecidableEq κ] [Nonempty κ] in
theorem four_at (X Y : Duo κ α) (b i : Bool) :
    four X Y (slotOf b i) = (if b then Y else X) i := by
  cases b <;> cases i <;> rfl

end Surface
end Plaquette
