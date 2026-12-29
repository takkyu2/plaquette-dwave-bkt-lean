module

public import Plaquette.WillowBank
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Ground-energy curvature for the physical two-molecule unit cell. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Matrix Tensor Plaquette.Lattice
open Mol.Cellar
namespace Dimer
open Crystal Mirror
set_option synthInstance.maxSize 4096

namespace Fold
open Surface Surface.Phase
variable {n d : ℕ} {g : ℝ} (S : Solid n) (a : Fin n) (b : Cycle d)

theorem open_curved (hg : 0 < g) (hd : 0 < d) (he : Even d) :
    Birch.Curved (twisted (S.physical d g) a b g S.ξ S.ζ) := by
  refine Willow.curved (open_sym S a b g) (gate_paired S a d g)
    (fun _ => mul_pos hg (positive_rate S _ _)) (open_full S a b hg)
    (gate_frozen S a b hg) (fun θ => twist_sym (S.physical_sym hd g) a b g S.ξ S.ζ θ) ?_
  intro β t
  have hh := phase_Z S g a b hd he β t
  rw [twistZ,Mirror.run] at hh
  rw [hh,Willow.physical]
  simp only [phased,Finset.sum_apply,Pi.smul_apply,rates]

theorem dimer_curved {U D μ t α r ξ ζ : ℝ} (hP : Range n U D μ t α r ξ ζ)
    (hg : 0 < g) (hd : 0 < d) (he : Even d) :
    Birch.Curved (twisted (h n d U D μ t α r ξ ζ g) a b g ξ ζ) := by
  obtain ⟨T,hs,_,hx,hz⟩ := hP.realize
  rw [← hs d g,← hx,← hz]
  exact open_curved T a b hg hd he

end Fold
end Dimer
end Mol
end Plaquette
