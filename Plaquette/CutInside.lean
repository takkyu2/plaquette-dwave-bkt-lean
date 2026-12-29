module

public import Plaquette.CutPocket
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

/-! Identification of the full physical Hamiltonian before splitting normal bonds. -/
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
open scoped Kronecker
variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable (S : Solid n) (g : ℝ)


def pace (a : Fin n) (x : Grid n d) :=
  (g * direction a x) • bus (stage x) (stage (Crystal.step a x)) S.ξ S.ζ

theorem local_eq (x : Grid n d) :
    localPart S g x = (∑ i, (raw (x,i)).atSite
      (core S.l.U S.l.d S.l.μ S.l.t S.l.α (paint x) i)) +
        g • hop S.r S.ξ S.ζ (.inl x) := by
  rw [hop,actual_tunnel (distinct _),attenuation,one_smul,smul_neg,smul_neg,smul_smul,
    coefficient,← sub_eq_add_neg]
  rfl

theorem pace_eq (a : Fin n) (x : Grid n d) :
    pace S g a x = -(g • ∑ i, ∑ j, hop S.r S.ξ S.ζ (.inr (a,x,i,j))) := by
  have he (i j) : tunnel (x,i) (Crystal.step a x,j) S.ξ =
      -conduit (atMol (x,i)) (atMol (Crystal.step a x,j)) S.ξ :=
    actual_tunnel (distinct (.inr (a,x,i,j))) _
  simp only [pace,bus,hop,coefficient,he,attenuation,fare,src,dst,
    smul_neg,smul_smul,Finset.smul_sum,sum_neg_distrib,neg_neg,stage,mul_assoc]

def actual (d : ℕ) : Op (Sites n d) :=
  h n d S.l.U S.l.d S.l.μ S.l.t S.l.α S.r S.ξ S.ζ g

theorem complete (d : ℕ) :
    actual S g d = (∑ x, localPart S g x) - ∑ a, ∑ x, pace S g a x := by
  rw [actual,h,h0,Fintype.sum_prod_type,Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type,local_eq,pace_eq,sum_add_distrib,sum_neg_distrib,sub_neg_eq_add,
    Finset.smul_sum,smul_add,add_assoc]

variable (a : Fin n) (b : Cycle d)
def lateral (i : Trans a) (x : Half a d) :=
  (g * direction i.val (cells a b false x)) •
    bus (desk a x) (desk a (x.1,Crystal.step i x.2)) S.ξ S.ζ

theorem aside (i : Trans a) (x : Half a d) (t : Bool) :
    cells a b t (x.1,Crystal.step i x.2) = Crystal.step i.val (cells a b t x) :=
  (Crystal.across a _ _ i).symm

theorem lateral_left (i : Trans a) (x : Half a d) :
    sendL a b (lateral S g a b i x) = pace S g i.val (cells a b false x) := by
  rw [sendL,lateral,map_smul,bus_left,docking_desk,docking_desk,aside,pace]

theorem lateral_right (i : Trans a) (x : Half a d) :
    sendR a b (lateral S g a b i x) = pace S g i.val (cells a b true x) := by
  have hn : x ≠ (x.1,Crystal.step i x.2) := fun e => step_ne i _ (congrArg Prod.snd e.symm)
  rw [sendR,lateral,map_smul,bus_right _ _ (common a x) (common a _) (disjoint_desk a hn),
    docking_desk,docking_desk,aside,smul_smul,mul_assoc,mul_comm (direction _ _),
    perpendicular,pace]

end Fold


end Dimer
end Mol
end Plaquette
