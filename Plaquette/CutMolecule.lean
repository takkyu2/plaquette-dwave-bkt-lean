module

public import Plaquette.DimerTransfer
public import Plaquette.WallField
public import Plaquette.Infrared
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

/-! The actual onsite polynomial in arbitrary embedded modes, without a choice of Fock order. -/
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


open Seven (slot)

def atCore (v : Orb ↪ ι) (l : Levels) (p : ℝ) (σ : Bool) :=
  (install v false).atSite (core l.U l.d l.μ l.t l.α p σ)

def band (v : Orb ↪ ι) (i j : Fin 7) := ∑ b, (-1:ℝ) •
    corrHop (v (slot i b)) (v (slot j b))

def countAt (v : Orb ↪ ι) (i : Fin 7) :=
  number (v (slot i false)) + number (v (slot i true))

def repel (v : Orb ↪ ι) := ∑ i, (-1:ℝ) •
  Mirror.hub (v (slot i false)) (v (slot i true))

theorem place_num (v : Orb ↪ ι) (i : Orb) :
    (install v false).atSite (number i) = number (v i) := by
  rw [← occupancy Fin.val,map_mul,Rep.tr,installed,occupancy]

theorem place_link (v : Orb ↪ ι) (i j : Fin 7) :
    (install v false).atSite (Seven.link i j).mat = band v i j := by
  rw [Seven.link,Seven.Rule.times_mat,band,← Finset.smul_sum]
  simp only [Seven.Rule.add,Seven.tr2_eq,map_add,map_smul,map_sum,Plaquette.hop,map_mul,Rep.tr,installed,
    Int.cast_neg,Int.cast_one,corrHop,sum_add_distrib,add_comm]

theorem place_rep (v : Orb ↪ ι) :
    (install v false).atSite Seven.repulsion.mat = repel v := by
  simp only [Seven.repulsion_eq,map_sum,map_sub,map_smul,map_add,map_mul,place_num,repel,
    Mirror.hub,neg_one_smul,neg_sub]

theorem structure_core (v : Orb ↪ ι) (l : Levels) (p : ℝ) (σ : Bool) :
    atCore v l p σ =
      (l.U/2) • repel v + p •
        ((band v 0 4 + band v 1 4 + (band v 2 5 + band v 3 5)) +
          l.t • (band v 0 6 + band v 1 6 + (band v 2 6 + band v 3 6)) +
          Local.polarity σ • (l.d • (band v 0 1 - band v 2 3) +
            l.μ • (countAt v 0 + countAt v 1 - (countAt v 2 + countAt v 3)) +
            l.α • (countAt v 4 - countAt v 5))) := by
  simp only [atCore,core,Seven.arms,Seven.hub,Seven.diagonals,Seven.corners,Seven.auxiliary,
    Seven.Rule.add,Seven.Rule.times_mat,Seven.nSite_eq,map_add,map_smul,place_rep,place_link,
    place_num,countAt,map_neg,Int.cast_neg,Int.cast_one,neg_one_smul,sub_eq_add_neg]

end Fold


end Dimer
end Mol
end Plaquette
