module

public import Plaquette.OpticBinLeft
public import Plaquette.OpticBinFlip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

/-! Ordered pairs in distinct bins with their exact time separations and endpoint padding. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open Matrix Tensor Plaquette.Lattice
open scoped Plaquette.Seven Matrix.Norms.L2Operator
namespace Optic
open Real
set_option synthInstance.maxSize 4096

open Time Filter Topology NormedSpace
open Surface (block scan scan_one scan_limit)
variable {κ : Type} [Fintype κ] [DecidableEq κ] {δ : ℝ}

variable {m : ℕ} {i j : Fin m}

def gapTime (δ : ℝ) (i j : Fin m) := sep δ i j - δ
def finalTime (δ : ℝ) (j : Fin m) := after δ j - δ

theorem gap_nn (hp : 0 ≤ δ) (h : i < j) : 0 ≤ gapTime δ i j := by
  have he : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast Fin.lt_def.mp h
  rw [gapTime,sep,sub_nonneg]
  exact le_mul_of_one_le_right hp (by linarith)

theorem final_nn (hp : 0 ≤ δ) (j : Fin m) : 0 ≤ finalTime δ j := by
  have he : (j.val:ℝ)+1 ≤ m := by exact_mod_cast j.isLt
  rw [finalTime,after,sub_nonneg]
  exact le_mul_of_one_le_right hp (by linarith)

theorem sum_gaps (δ : ℝ) (i j : Fin m) :
    before δ i + (δ + gapTime δ i j + δ) + finalTime δ j = length m δ := by
  rw [gapTime,finalTime,← span_time δ i j];ring

theorem rev_time (δ : ℝ) (i : Fin m) : before δ i.rev = finalTime δ i := by
  rw [before,finalTime,after,Fin.val_rev,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one]
  ring

theorem rev_sep (δ : ℝ) (i j : Fin m) : sep δ j.rev i.rev = sep δ i j := by
  rw [sep,sep,Fin.val_rev,Fin.val_rev,Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
  push_cast
  ring

def soaked (H : Sq κ) (δ : ℝ) (A : Bool → Sq κ) (b : Bool) := lone H δ (A b)
def doubleBin (H : Sq κ) (A : Bool → Sq κ) (δ : ℝ) (i j : Fin m) :=
  stripe H (before δ i) (gapTime δ i j) (finalTime δ j) (soaked H δ A) (soaked H δ A)

theorem part_flip (l : Levels) (δ : ℝ) (i j : Fin m) :
    part l δ j.rev i.rev = part l δ i j := by
  by_cases h : i < j
  · have he : j.rev < i.rev := by simp [h]
    rw [part,ite_eq_left he,part,ite_eq_left h,kernel_at _ _ he,kernel_at _ _ h,rev_sep]
  simp [part,h]

end Optic
end Mol
end Plaquette
