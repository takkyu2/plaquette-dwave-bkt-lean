module

public import Plaquette.CutInside
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

/-! Internal normal bonds use opposite spatial orientations; the seam consists of two faces. -/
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

def ladder (j : Fin d) (t : Crystal.Slice a d) :=
  (g * Crystal.s a t) •
    bus (desk a (j.castSucc,t)) (desk a (j.succ,t)) S.ξ S.ζ

def edge (t : Bool × Crystal.Slice a d) :=
  (g * Crystal.s a t.2) •
    bus (stage (cells a b false (Surface.rim d t))) (stage (cells a b true (Surface.rim d t))) S.ξ S.ζ

theorem ladder_left (j : Fin d) (t : Crystal.Slice a d) :
    sendL a b (ladder S g a j t) = pace S g a (cell a (ahead b j.castSucc) t) := by
  rw [sendL,ladder,map_smul,bus_left,docking_desk,docking_desk,pace,normal,Crystal.along,next_ahead]
  rfl

theorem ladder_right (j : Fin d) (t : Crystal.Slice a d) :
    sendR a b (ladder S g a j t) = pace S g a (cell a (Crystal.back b j.succ) t) := by
  have hn : ((j.castSucc,t) : Half a d) ≠ (j.succ,t) := by
    intro h
    have he := congrArg (fun z : Half a d => z.1.val) h
    simp at he
  rw [sendR,ladder,map_smul,bus_right _ _ (common a _) (common a _) (disjoint_desk a hn),
    docking_desk,docking_desk,parallel_sign,one_smul,pace,normal,Crystal.along,next_back,bus_reverse]
  rfl

theorem front (t : Crystal.Slice a d) :
    pace S g a (cell a (Crystal.back b 0) t) = edge S g a b (false,t) := by
  rw [pace,normal,Crystal.along,behind,edge,bus_reverse]
  simp only [Surface.rim,bank,cells,Bool.false_eq_true,ite_false,ite_true,in_front]

theorem far (t : Crystal.Slice a d) :
    pace S g a (cell a (ahead b (Fin.last d)) t) = edge S g a b (true,t) := by
  rw [pace,normal,Crystal.along,middle,edge]
  rfl

def vertical (a : Fin n) (d : ℕ) := ∑ j : Fin d, ∑ t, ladder S g a j t

theorem normal_sum :
    (∑ x, pace S g a x) = (sendL a b (vertical S g a d) + sendR a b (vertical S g a d)) +
      ∑ t, edge S g a b t := by
  rw [split_grid a b,Fin.sum_univ_castSucc,Fin.sum_univ_succ
    (f := fun j => ∑ t, pace S g a (cell a (Crystal.back b j) t))]
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,front,far,vertical,map_sum,
    ladder_left,ladder_right]
  abel

end Fold


end Dimer
end Mol
end Plaquette
