module

public import Plaquette.CutArch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

/-! Exact two-species decomposition at the cut, separating the bright channel. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven Matrix.Norms.L2Operator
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


def fraction (ζ : ℝ) (s : Bool) := if s then ζ/2 else (2-ζ)/2

def merge (v : Station ι) (s : Bool) (k : Port) (q : Bool) :=
  signal (v false) k q + Local.polarity s • signal (v true) k q

def package (v : Station ι) (s : Bool) (k : Port) :=
  ∑ q, merge v s k q ⊗ₖ merge v s k q

theorem merge_grade (v : Station ι) (s : Bool) (k : Port) (q : Bool) :
    Grade (Mirror.parity ι) (merge v s k q) (-1) :=
  (signal_grade ..).add ((signal_grade ..).scale _)

theorem package_eq (v : Station ι) (s : Bool) (k : Port) :
    package v s k = arch (v false) (v false) k + arch (v true) (v true) k +
      Local.polarity s • (arch (v false) (v true) k + arch (v true) (v false) k) := by
  rw [package,arch,arch,arch,arch,← sum_add_distrib,← sum_add_distrib,Finset.smul_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  simp only [merge,add_kronecker,kronecker_add,smul_kronecker,kronecker_smul,smul_smul,smul_add,
    show Local.polarity s * Local.polarity s = 1 by cases s <;> norm_num [Local.polarity],one_smul]
  abel

theorem species (v : Station ι) (ζ : ℝ) (k : Port) :
    ∑ s, fraction ζ s • package v s k =
      ∑ i, ∑ j, fare ζ i j • arch (v i) (v j) k := by
  simp only [Fintype.sum_bool,package_eq]
  norm_num [fraction,fare,Local.polarity]
  module

theorem summed (v : Station ι) (ξ ζ : ℝ) :
    ∑ k, ∑ s, (weight ξ k * fraction ζ s) • package v s k =
      ∑ i, ∑ j, fare ζ i j • ∑ k, weight ξ k • arch (v i) (v j) k := by
  simp only [mul_smul,← Finset.smul_sum,species]
  simp only [Finset.smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => smul_comm _ _ _

end Fold


end Dimer
end Mol
end Plaquette
