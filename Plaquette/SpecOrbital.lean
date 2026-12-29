module

public import Plaquette.Physical
public import Plaquette.DimerPhysical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! Identifying local fermion operators with the signed creations of the independent electronic specification. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
namespace Dimer
namespace Direct
open scoped Plaquette.Seven Matrix.Norms.L2Operator
open Matrix Plaquette.Lattice Crystal
open Seven (slot)
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
variable {n d : ℕ}
variable (u : Index n d)

theorem raw_create (i : Orb) :
    (raw u).atSite (create Fin.val i) = create order (u,i) :=
  installed (atMol u) false i

theorem raw_number (i : Orb) :
    (raw u).atSite (number i) = number (u,i) := by
  rw [← occupancy Fin.val,← occupancy order,map_mul,Rep.tr,raw_create]

theorem count_at (i : Fin 7) :
    (raw u).atSite (Seven.nSite i).mat = Spec.Dimer.countAt u i := by
  rw [Seven.nSite_eq,map_add,raw_number,raw_number]
  rfl

theorem line_at (i j : Fin 7) :
    (raw u).atSite (Seven.link i j).mat = Spec.Dimer.line u i j := by
  simp only [Seven.link_eq,both,map_neg,map_add,Rep.tr,map_sum,Plaquette.hop,map_mul,raw_create]
  rfl

theorem on_site :
    (raw u).atSite Seven.repulsion.mat = Spec.Dimer.onsite u := by
  simp only [Seven.repulsion_eq,map_sum,map_sub,map_smul,map_add,map_mul,raw_number]
  rfl

theorem core_at (U D μ t α : ℝ) :
    (raw u).atSite (core U D μ t α (paint u.1) u.2) = Spec.Dimer.core U D μ t α u := by
  simp only [core,Seven.arms,Seven.hub,Seven.diagonals,Seven.corners,Seven.auxiliary,
    Seven.Rule.add,Seven.Rule.times_mat,Int.cast_neg,Int.cast_one,neg_smul,one_smul,
    map_add,map_sub,map_smul,on_site,line_at,count_at,← sub_eq_add_neg]
  rfl

end Direct
end Dimer
end Mol
end Plaquette
