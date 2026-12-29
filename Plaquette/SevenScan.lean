module

public import Plaquette.SevenScan00
public import Plaquette.SevenScan01
public import Plaquette.SevenScan02
public import Plaquette.SevenScan03
public import Plaquette.SevenScan04
public import Plaquette.SevenScan05
public import Plaquette.SevenScan06
public import Plaquette.SevenScan07

/-! Closed row checks on disjoint intervals. -/
@[expose] public section
namespace Plaquette.Seven.Trial
set_option maxRecDepth 4096
set_option maxHeartbeats 16000000

theorem SevenScanComplete : Covers (stable sample) 0 16384 :=
  (Covers.join (Covers.join (Covers.join SevenScanBlock0 SevenScanBlock1) (Covers.join SevenScanBlock2 SevenScanBlock3)) (Covers.join (Covers.join SevenScanBlock4 SevenScanBlock5) (Covers.join SevenScanBlock6 SevenScanBlock7)))

end Plaquette.Seven.Trial
