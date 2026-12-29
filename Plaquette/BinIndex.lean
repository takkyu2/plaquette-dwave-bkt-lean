module

public import Plaquette.BinCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

/-! Shift identities for the first time bin and its tail. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Matrix Tensor Mirror
open scoped Kronecker Matrix.Norms.Operator
open Plaquette.Lattice Plaquette.Lattice.Time Mol.Optic
open NormedSpace Filter Topology
set_option synthInstance.maxSize 4096
variable {κ : Type} [Fintype κ] [DecidableEq κ]

variable {m : ℕ} (H : Sq κ) (δ : ℝ)
def oneBin (X : Sq κ) (i : Fin m) :=
  Mol.Optic.frame H (before δ i) (finalTime δ i) X

theorem initial_bin (X : Sq κ) :
    oneBin H δ X (0:Fin (m+1)) = X * heat H (length m δ) := by
  have hs : finalTime δ (0:Fin (m+1)) = length m δ := by
    simp [finalTime,after,length];ring
  simp only [oneBin,Mol.Optic.frame,hs,before,Fin.val_zero,Nat.cast_zero,mul_zero,heat_zero,one_mul]

theorem later_time (i : Fin m) : before δ i.succ = δ + before δ i ∧
    finalTime δ i.succ = finalTime δ i := by
  simp only [before,finalTime,after,Fin.val_succ,Nat.cast_add,Nat.cast_one]
  constructor <;> ring

theorem later_bin (X : Sq κ) (i : Fin m) :
    oneBin H δ X i.succ = heat H δ * oneBin H δ X i := by
  simp only [oneBin,Mol.Optic.frame,(later_time δ i).1,(later_time δ i).2,heat_add,Matrix.mul_assoc]

theorem later_pair (A : Bool → Sq κ) (i j : Fin m) :
    doubleBin H A δ i.succ j.succ = heat H δ * doubleBin H A δ i j := by
  have he : gapTime δ i.succ j.succ = gapTime δ i j := by
    simp only [gapTime,sep,Fin.val_succ,Nat.cast_add,Nat.cast_one];ring
  simp only [doubleBin,Mol.Optic.stripe,Mol.Optic.frame,(later_time δ i).1,(later_time δ j).2,
    he,heat_add,Matrix.mul_assoc]

theorem initial_pair (A : Bool → Sq κ) (j : Fin m) :
    doubleBin H A δ 0 j.succ =
      soaked H δ A false * oneBin H δ (soaked H δ A true) j -
      soaked H δ A true * oneBin H δ (soaked H δ A false) j := by
  have he : gapTime δ 0 j.succ = before δ j := by
    simp [gapTime,sep,before];ring
  simp only [doubleBin,Mol.Optic.stripe,Mol.Optic.frame,he,(later_time δ j).2,before,
    Fin.val_zero,Nat.cast_zero,mul_zero,heat_zero,one_mul,Mol.Optic.two,oneBin,
    Matrix.sub_mul,Matrix.mul_assoc]

end Surface
end Plaquette
