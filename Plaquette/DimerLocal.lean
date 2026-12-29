module

public import Plaquette.DimerOrient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! The physical one-cell contribution of the seven-site molecule, with all signed hopping and potential terms. -/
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


open Local (polarity)
open Seven (slot orbital_slot nSite nSite_eq point0 point1 point2 point3 point4 point5 point6)

def core (U d μ t α : ℝ) (p : ℝ) (σ : Bool) :=
  (U/2) • Seven.repulsion.mat +
    p • (Seven.arms.mat + t • Seven.hub.mat +
      polarity σ • (d • Seven.diagonals.mat + μ • Seven.corners.mat + α • Seven.auxiliary.mat))

theorem changed_site (p b : Bool) (i : Fin 7) :
    (localChange p b).push (nSite i).mat = (nSite (switch b i)).mat := by
  simp only [nSite_eq,map_add,changed_num,orbital_slot]

theorem changed_arms (p b : Bool) :
    (localChange p b).push Seven.arms.mat = polarity p • Seven.arms.mat := by
  cases p <;> cases b <;>
    norm_num [Seven.arms,Seven.Rule.add,changed_link,polarity,Seven.pole,switch,
      point0,point1,point2,point3,point4,point5] <;> module

theorem changed_hub (p b : Bool) :
    (localChange p b).push Seven.hub.mat = polarity p • Seven.hub.mat := by
  cases p <;> cases b <;>
    norm_num [Seven.hub,Seven.Rule.add,changed_link,polarity,Seven.pole,switch,
      point0,point1,point2,point3,point6] <;> module

theorem changed_diagonals (p b : Bool) :
    (localChange p b).push Seven.diagonals.mat = polarity b • Seven.diagonals.mat := by
  cases p <;> cases b <;>
    norm_num [Seven.diagonals,Seven.Rule.add,Seven.Rule.times_mat,changed_link,polarity,Seven.pole,switch,
      point0,point1,point2,point3] <;> module

theorem changed_corners (p b : Bool) :
    (localChange p b).push Seven.corners.mat = polarity b • Seven.corners.mat := by
  cases b <;> norm_num [Seven.corners,Seven.Rule.add,Seven.Rule.times_mat,changed_site,
      polarity,switch,point0,point1,point2,point3]; module

theorem changed_auxiliary (p b : Bool) :
    (localChange p b).push Seven.auxiliary.mat = polarity b • Seven.auxiliary.mat := by
  cases b <;> norm_num [Seven.auxiliary,Seven.Rule.add,Seven.Rule.times_mat,changed_site,
      polarity,switch,point4,point5]; module

theorem changed_h (U d μ t α : ℝ) (p σ : Bool) :
    (localChange p (xor p σ)).push (Seven.h U d μ t α) =
      core U d μ t α (polarity p) σ := by
  rw [Seven.h,core]
  simp only [map_add,map_smul,changed_rep,changed_arms,changed_hub,changed_diagonals,
    changed_corners,changed_auxiliary,
    show polarity (xor p σ) = polarity p * polarity σ by cases p <;> cases σ <;> norm_num [polarity]]
  module

end Dimer
end Mol
end Plaquette
