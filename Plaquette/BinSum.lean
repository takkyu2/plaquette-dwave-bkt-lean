module

public import Plaquette.BinOne
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

/-! Exact decomposition by ordered occupied bins, including the coincident-bin contribution. -/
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

variable (H : Sq κ) (δ : ℝ) (A : Bool → Sq κ) {m : ℕ}
def sameBin (w : Fin m → ℝ) :=
  ∑ i, w i ^ 2 • oneBin H δ (twoHeat ((-δ) • H) A) i
def distinctBins (w : Fin m → ℝ) :=
  ∑ i, ∑ j, if i < j then (w i*w j) • doubleBin H A δ i j else 0

theorem sameBin_cons (w : Fin (m+1) → ℝ) :
    sameBin H δ A w =
    w 0 ^ 2 • oneBin H δ (twoHeat ((-δ) • H) A) (0 : Fin (m+1)) +
      heat H δ * sameBin H δ A (fun i => w i.succ) := by
  rw [sameBin,Fin.sum_univ_succ]
  simp only [sameBin,later_bin,Finset.mul_sum,Matrix.mul_smul]

theorem distinctBins_cons (w : Fin (m+1) → ℝ) :
    distinctBins H δ A w =
      (∑ j : Fin m, (w 0*w j.succ) • doubleBin H A δ 0 j.succ) +
      heat H δ * distinctBins H δ A (fun i => w i.succ) := by
  rw [distinctBins,Fin.sum_univ_succ,Fin.sum_univ_succ]
  congr 1
  · simp
  rw [distinctBins,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_succ,Finset.mul_sum]
  simp only [Fin.not_lt_zero,ite_false,zero_add,Fin.succ_lt_succ_iff,later_pair,mul_ite,
    Matrix.mul_smul,mul_zero]

theorem sequence_pair [Nonempty κ] (w : Fin m → ℝ) :
    sequence H δ A w univ = sameBin H δ A w + distinctBins H δ A w := by
  induction m with
  | zero => simp [sequence_nil,origin,sameBin,distinctBins]
  | succ m ih =>
    rw [sequence_pair_step,ih,sameBin_cons,distinctBins_cons,mul_add]
    abel

end Surface
end Plaquette
