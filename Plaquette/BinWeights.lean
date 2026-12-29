module

public import Plaquette.BinSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

/-! Off-diagonal kernel weights annihilate the entire coincident-bin block, not just its leading term. -/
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

variable (l : Mol.Levels) (m : ℕ) (δ : ℝ) (H : Sq κ) (A : Bool → Sq κ)

theorem sameBin_zero : ∑ a : Fin m, mult l δ a • sameBin H δ A (vec l δ a) = 0 := by
  simp only [sameBin,Finset.smul_sum,smul_smul]
  rw [sum_comm]
  refine sum_eq_zero fun i _ => ?_
  rw [← sum_smul]
  simp only [sq,← mul_assoc,mult_sum,kernel_zero,zero_div,zero_smul]

theorem distinctBins_weight :
    ∑ a : Fin m, mult l δ a • distinctBins H δ A (vec l δ a) =
      Mol.Optic.blend l δ (doubleBin H A δ (m:=m)) := by
  simp only [distinctBins,Finset.smul_sum,Mol.Optic.blend]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  by_cases he : i < j
  · simp only [he,ite_true,smul_smul,← sum_smul,← mul_assoc,mult_sum,Mol.Optic.part]
  simp [he,part]

theorem weighted_bins [Nonempty κ] :
    ∑ a : Fin m, mult l δ a • sequence H δ A (vec l δ a) univ =
      Mol.Optic.blend l δ (doubleBin H A δ (m:=m)) := by
  simp only [sequence_pair,smul_add,sum_add_distrib,sameBin_zero,zero_add,distinctBins_weight]

end Surface
end Plaquette
