module

public import Plaquette.MolGridMap
public import Plaquette.MolLevels
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! The two physical orientations have exactly the same local Hamiltonian in their own frames. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Mol
open scoped Plaquette.Seven
open Molecule (Atom)
open Matrix
open Seven (slot)

def occ (j : Fin 7) := number (slot j false) + number (slot j true)
def rep (j : Fin 7) := number (slot j false) * number (slot j true)
def line (j k : Fin 7) := (Seven.link j k).mat
def atomCost (s : Bool) (U μ α h : ℝ) (j : Fin 7) :=
  U • rep j + (-U/2 + Molecule.pm s * Molecule.offset μ α (face s j) - h) • occ j

theorem occ_sum : numberOp = ∑ j, occ j := by
  have e : Matrix.diagonal Seven.total =
      Matrix.diagonal (Seven.nSpin false) + Matrix.diagonal (Seven.nSpin true) := by
    rw [diagonal_add]
    exact congrArg diagonal (funext Seven.total_eq)
  simp only [numberOp,e,Seven.full,occ,sum_add_distrib]

theorem onsite_atom (s : Bool) (U μ α h : ℝ) :
    ∑ j, atomCost s U μ α h j =
      (U/2) • Seven.repulsion.mat + μ • Seven.corners.mat + α • Seven.auxiliary.mat -
        h • numberOp := by
  have er : Seven.repulsion.mat = ∑ j, ((2:ℝ) • rep j - occ j) := Seven.repulsion_eq
  have ep : ∑ j, (Molecule.pm s * Molecule.offset μ α (face s j)) • occ j =
      μ • Seven.corners.mat + α • Seven.auxiliary.mat := by
    rw [potentials]
    simp [Seven.corners,Seven.auxiliary,Seven.Rule.times,Seven.Rule.add,
      Seven.nSite,Seven.occAt_num,occ,sub_eq_add_neg]
    abel
  simp only [atomCost,sub_smul,add_smul,sum_sub_distrib,sum_add_distrib,← smul_sum]
  rw [er,sum_sub_distrib,← smul_sum,occ_sum,ep]
  module

theorem hopping_atom (s : Bool) (d t : ℝ) :
    ∑ k, readLink line s (Molecule.core d t s k) =
      Seven.arms.mat + t • Seven.hub.mat + d • Seven.diagonals.mat := by
  rw [links]
  simp [line,Seven.arms,Seven.hub,Seven.diagonals,Seven.Rule.add,Seven.Rule.times,sub_eq_add_neg]

theorem grid_h (s : Bool) (U d μ t α h : ℝ) :
    Seven.h U d μ t α - h • numberOp = (∑ j, atomCost s U μ α h j) +
      ∑ k, readLink line s (Molecule.core d t s k) := by
  rw [onsite_atom,hopping_atom,Seven.h]
  abel

end Mol
end Plaquette
