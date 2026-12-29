module

public import Plaquette.Physical
public import Plaquette.IrisArray

/-! Spin and spatial transformation laws in the independent specification. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Result
open Filter Topology
set_option synthInstance.maxSize 4096

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

theorem character_report : Spec.Result.DWave := Iris.d_wave

end Result
end Plaquette
