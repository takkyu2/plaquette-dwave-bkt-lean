module

public import Plaquette.Physical
public import Plaquette.RingReport

/-! Match the equation of state and the two equilibrium ensembles on the physical Fock spaces. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Result
open Filter Topology
set_option synthInstance.maxSize 4096

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

theorem equivalence_report : Spec.Result.Equivalence := same_width


end Result
end Plaquette
