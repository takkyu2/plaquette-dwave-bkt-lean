module

public import Plaquette.MolCellColumn
public import Plaquette.MolCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! One-square compression of the two physical orientations of the d-wave source. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Plaquette.Cellar

namespace Cellar
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology
open scoped Matrix.Norms.L2Operator
variable {ι κ α : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable {J : Type} [Fintype J] [DecidableEq J]
open scoped Kronecker

variable {l : Levels} {d U : ℝ}

variable {M : Tag J → Rep κ} {i j : Tag J} {A B : Op Orb} {X Y : Sq κ}

def source (b : Bool) := if b then pairD else pairDᵀ
def sourceAt (M : Tag J → Rep κ) (f : ℕ → Tag J) (n : ℕ) (b : Bool) :=
  (M (f n)).atSite (source b)

theorem pair_up (l : Levels) : low l * pairD * low l = m0 l • (floorOp l).op up := by
  change _ = m0 l • (row l).extend up
  rw [Crown.up,Crown.down,transpose_single,Units.single,one_smul]
  exact compressed_d l

theorem pair_source (l : Levels) (b : Bool) :
    low l * source b * low l = m0 l • (floorOp l).op (ladder b) := by
  cases b
  · have hh := congrArg Matrix.transpose (pair_up l)
    rw [transpose_mul,transpose_mul,(low_proj l).symm.eq,← Matrix.mul_assoc,transpose_smul,
      ← Corner.tr,up_tr] at hh
    exact hh
  exact pair_up _

theorem source_cost (S : Rep κ) (b : Bool) : ‖S.atSite (source b)‖ ≤ 1 := by
  cases b
  · rw [source,ite_eq_right Bool.false_ne_true,S.tr,norm_tr]; exact S.pairD_cap
  exact S.pairD_cap

theorem source_even (b : Bool) : Commute parity (source b) := by
  have hh : Commute parity pairD := by
    rw [pairD,Seven.pairD,D]
    apply Commute.smul_right
    apply Commute.sum_right
    intro i _
    apply Commute.smul_right
    rw [singlet]
    exact (turn_mul (parity_C _) (parity_C _)).add_right
      (turn_mul (parity_C _) (parity_C _))
  cases b
  · have ht := commute_tr hh
    rw [Mol.parity_sym.eq] at ht
    exact ht
  exact hh

end Cellar
end Mol
end Plaquette
