module

public import Plaquette.SailAngle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-! One orientation of each channel couples to the forward electron hop through the selected seam. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven Matrix.Norms.Operator
open Matrix Tensor Plaquette.Lattice
open Mol.Cellar

namespace Dimer
open Crystal Mirror
open Crystal (step)
set_option synthInstance.maxSize 4096
variable {κ : Type} [Fintype κ] [DecidableEq κ] {n d : ℕ}


namespace Fold
open Surface
open Crystal (step)
open scoped Kronecker
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Surface.Bins Mol.Optic Time
variable {N m : ℕ} {β δ g : ℝ} {I J : Type}


open Surface.Phase Filter Topology

open NormedSpace

variable (e : ι ⊕ ι ≃ κ) (r : Signs ι)
def singleArch (v w : Orb ↪ ι) (k : Port) :=
  signal v k false ⊗ₖ signal w k false

theorem single_push (v w : Orb ↪ ι) {y : ℝ} (hr : ∀ j, r.val (w j) = y) (k : Port) :
    (Mirror.port e r).push (singleArch v w k) =
      y • (signal (land e false v) k false * signal (land e true w) k true) := by
  simp only [singleArch,signal,Fintype.sum_bool,add_kronecker,kronecker_add,
    smul_kronecker,kronecker_smul,modeOp,ite_true,Bool.false_eq_true,ite_false,
    map_add,map_smul,across_up,hr,land,Surface.put,Plaquette.hop,add_mul,mul_add,smul_add,
    Matrix.smul_mul,Matrix.mul_smul]
  module

def singleChannel (v : Station ι) (s : Bool) (k : Port) :=
  merge v s k false ⊗ₖ merge v s k false

theorem channel_eq (v : Station ι) (s : Bool) (k : Port) :
    singleChannel v s k =
      singleArch (v false) (v false) k + singleArch (v true) (v true) k +
        Local.polarity s • (singleArch (v false) (v true) k + singleArch (v true) (v false) k) := by
  simp only [singleChannel,singleArch,merge,add_kronecker,kronecker_add,smul_kronecker,
    kronecker_smul,smul_smul,smul_add,show Local.polarity s * Local.polarity s = 1 by
      cases s <;> norm_num [Local.polarity],one_smul]
  abel

theorem singles (v : Station ι) (ζ : ℝ) (k : Port) :
    ∑ s, fraction ζ s • singleChannel v s k =
      ∑ i, ∑ j, fare ζ i j • singleArch (v i) (v j) k := by
  simp only [Fintype.sum_bool,channel_eq]
  norm_num [fraction,fare,Local.polarity]
  module

theorem single_sum (v : Station ι) (ξ ζ : ℝ) :
    ∑ k, ∑ s, (weight ξ k * fraction ζ s) • singleChannel v s k =
      ∑ i, ∑ j, fare ζ i j • ∑ k, weight ξ k • singleArch (v i) (v j) k := by
  simp only [mul_smul,← Finset.smul_sum,singles]
  simp only [Finset.smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => smul_comm _ _ _

def moving (v w : Station ι) (ξ ζ : ℝ) :=
  ∑ i, ∑ j, fare ζ i j • ∑ k, weight ξ k • (signal (v i) k false * signal (w j) k true)

theorem push_single (v : Station ι) {y : ℝ} (hr : ∀ i j, r.val (v i j) = y) (ξ ζ : ℝ) :
    (Mirror.port e r).push (∑ k, ∑ s, (weight ξ k * fraction ζ s) • singleChannel v s k) =
      y • moving (docking e false v) (docking e true v) ξ ζ := by
  rw [single_sum,moving]
  simp only [map_sum,map_smul,Finset.smul_sum,docking]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [single_push e r _ _ (hr j)]
  module

end Fold


end Dimer
end Mol
end Plaquette
