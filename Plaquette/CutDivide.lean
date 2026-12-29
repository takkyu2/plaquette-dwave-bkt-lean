module

public import Plaquette.CutNormal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

/-! Both restrictions, both faces, and the scalar shift in the physical exponent. -/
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

variable (S : Solid n) (g : ℝ)


variable (a : Fin n) (b : Cycle d)

theorem half_sum (f : Grid n d → Op (Sites n d)) :
    (∑ x, f x) = (∑ x, f (cells a b false x)) + (∑ x, f (cells a b true x)) := by
  rw [split_grid a b,Fintype.sum_prod_type,Fintype.sum_prod_type]
  rfl

theorem locals_split :
    (∑ x, localPart S g x) =
      sendL a b (∑ x, here S g a b x) + sendR a b (∑ x, here S g a b x) := by
  rw [half_sum a b]; simp only [map_sum,here_left,here_right]

def transversePart := ∑ i, ∑ x, lateral S g a b i x

theorem lateral_split :
    (∑ i : Trans a, ∑ x, pace S g i.val x) =
      sendL a b (transversePart S g a b) + sendR a b (transversePart S g a b) := by
  simp only [transversePart,map_sum,lateral_left,lateral_right,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => (half_sum a b _).trans sum_add_distrib.symm

def slab := vertical S g a d + transversePart S g a b - (∑ x, here S g a b x) +
    (S.baseline d/2) • (1 : Op (Strip a d))

theorem slab_grade : Grade (Mirror.parity (Strip a d)) (slab S g a b) 1 := by
  have hh : Grade (Mirror.parity (Strip a d)) 1 1 := by simp [Grade]
  refine (grade_sub (Grade.add ?_ ?_) (Grade.sum fun _ _ => pocket_grade ..)).add (hh.scale _)
  · exact Grade.sum fun _ _ => Grade.sum fun _ _ => (bus_grade ..).scale _
  · exact Grade.sum fun _ _ => Grade.sum fun _ _ => (bus_grade ..).scale _

theorem divide (hd : 0 < d) :
    -((S.transfer hd).total g) = sendL a b (slab S g a b) + sendR a b (slab S g a b) +
      ∑ t, edge S g a b t := by
  rw [S.total hd]
  change -(actual S g d - S.baseline d • (1:Op (Sites n d))) = _
  rw [complete,split_axis a,locals_split S g a b,lateral_split S g a b,normal_sum S g a b]
  simp only [slab,map_add,map_sub,map_smul,map_one]
  module

end Fold


end Dimer
end Mol
end Plaquette
