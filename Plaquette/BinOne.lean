module

public import Plaquette.BinIndex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

/-! The singleton sum and two-field recurrence with arbitrary mode coefficients. -/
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

variable [Nonempty κ] (H : Sq κ) (δ : ℝ) (A : Bool → Sq κ) {m : ℕ}

theorem sequence_one (w : Fin m → ℝ) (b : Bool) :
    sequence H δ A w {b} = ∑ i, w i • oneBin H δ (soaked H δ A b) i := by
  induction m with
  | zero => simp [sequence_nil,origin]
  | succ m ih =>
    rw [sequence_cons,pr_one,block_null,block_one,lone_scale,ih,sequence_zero,Fin.sum_univ_succ,
      initial_bin]
    simp only [later_bin,Finset.mul_sum,Matrix.mul_smul,Matrix.smul_mul,soaked,heat]
    rw [add_comm]

theorem sequence_pair_step (w : Fin (m+1) → ℝ) :
    sequence H δ A w univ =
    heat H δ * sequence H δ A (fun i => w i.succ) univ +
    w 0 ^ 2 • oneBin H δ (twoHeat ((-δ) • H) A) (0 : Fin (m+1)) +
    ∑ j : Fin m, (w 0*w j.succ) • doubleBin H A δ 0 j.succ := by
  rw [sequence_cons,pr_two,block_null,jets_uniform,sequence_zero,block_one,block_one,
    lone_scale,lone_scale,sequence_one,sequence_one,initial_bin]
  simp only [initial_pair,soaked,Finset.mul_sum,Matrix.mul_smul,Matrix.smul_mul,
    smul_sub,smul_smul,sum_sub_distrib,heat,mul_comm _ (w 0)]
  abel

end Surface
end Plaquette
