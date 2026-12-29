module

public import Plaquette.PrismScan00
public import Plaquette.PrismScan01
public import Plaquette.PrismScan02
public import Plaquette.PrismScan03
public import Plaquette.PrismScan04
public import Plaquette.PrismScan05
public import Plaquette.PrismScan06
public import Plaquette.PrismScan07
public import Plaquette.PrismScan08
public import Plaquette.PrismScan09
public import Plaquette.PrismScan10
public import Plaquette.PrismScan11
public import Plaquette.PrismScan12
public import Plaquette.PrismScan13
public import Plaquette.PrismScan14
public import Plaquette.PrismScan15

/-! Closed row checks on disjoint intervals. -/
@[expose] public section
namespace Plaquette.Seven.Prism.Data
set_option maxRecDepth 4096
set_option maxHeartbeats 16000000

theorem PrismScanComplete : Covers (window pair) 0 16384 :=
  (Covers.join (Covers.join (Covers.join (Covers.join PrismScanBlock0 PrismScanBlock1) (Covers.join PrismScanBlock2 PrismScanBlock3)) (Covers.join (Covers.join PrismScanBlock4 PrismScanBlock5) (Covers.join PrismScanBlock6 PrismScanBlock7))) (Covers.join (Covers.join (Covers.join PrismScanBlock8 PrismScanBlock9) (Covers.join PrismScanBlock10 PrismScanBlock11)) (Covers.join (Covers.join PrismScanBlock12 PrismScanBlock13) (Covers.join PrismScanBlock14 PrismScanBlock15))))

end Plaquette.Seven.Prism.Data
