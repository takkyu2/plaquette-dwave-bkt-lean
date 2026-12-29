module

public import Plaquette.Physical
public import Plaquette.CrystalReport

/-! The two crystal formulations use identical spin orbitals and pair matrices. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Result
open Filter Topology
set_option synthInstance.maxSize 4096

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

theorem cube_report : Spec.Result.Cubic := in_space

theorem sheet_report : Spec.Result.Planar := by
  intro δ hδ g hg hi
  obtain ⟨hp,hg',hs⟩ := in_plane δ hδ g hg hi
  refine ⟨?_,hg',hs⟩
  intro d hd he β
  refine ⟨?_,(hp d hd he β).2⟩
  intro x y hxy k hr
  apply (hp d hd he β).1 x y hxy k
  refine hr.imp_right ?_
  intro h
  clear hxy hr
  induction h with
  | stay => exact .stay
  | next _ a h ih => exact .next ih a h

theorem box_report : Spec.Result.FiniteCrystal := by
  refine ⟨at_half.1,?_⟩
  intro n d he δ g β hg hb a b
  have h := at_half.2 n d he δ g β hg hb a b
  exact ⟨h.real,h.pos,h.periodic,h.lower,h.finite_diff,h.positive⟩

end Result
end Plaquette
