module

public import Plaquette.SevenProbe

/-! Closed row checks on disjoint intervals. -/
@[expose] public section
namespace Plaquette.Seven.Trial
set_option maxRecDepth 4096
set_option maxHeartbeats 16000000
theorem SevenScanAt12288 : segment (stable sample) 12288 128 = true := by decide +kernel
theorem SevenScanAt12416 : segment (stable sample) 12416 128 = true := by decide +kernel
theorem SevenScanAt12544 : segment (stable sample) 12544 128 = true := by decide +kernel
theorem SevenScanAt12672 : segment (stable sample) 12672 128 = true := by decide +kernel
theorem SevenScanAt12800 : segment (stable sample) 12800 128 = true := by decide +kernel
theorem SevenScanAt12928 : segment (stable sample) 12928 128 = true := by decide +kernel
theorem SevenScanAt13056 : segment (stable sample) 13056 128 = true := by decide +kernel
theorem SevenScanAt13184 : segment (stable sample) 13184 128 = true := by decide +kernel
theorem SevenScanAt13312 : segment (stable sample) 13312 128 = true := by decide +kernel
theorem SevenScanAt13440 : segment (stable sample) 13440 128 = true := by decide +kernel
theorem SevenScanAt13568 : segment (stable sample) 13568 128 = true := by decide +kernel
theorem SevenScanAt13696 : segment (stable sample) 13696 128 = true := by decide +kernel
theorem SevenScanAt13824 : segment (stable sample) 13824 128 = true := by decide +kernel
theorem SevenScanAt13952 : segment (stable sample) 13952 128 = true := by decide +kernel
theorem SevenScanAt14080 : segment (stable sample) 14080 128 = true := by decide +kernel
theorem SevenScanAt14208 : segment (stable sample) 14208 128 = true := by decide +kernel

theorem SevenScanBlock6 : Covers (stable sample) 12288 14336 :=
  (Covers.join (Covers.join (Covers.join (Covers.join (from_segment SevenScanAt12288) (from_segment SevenScanAt12416)) (Covers.join (from_segment SevenScanAt12544) (from_segment SevenScanAt12672))) (Covers.join (Covers.join (from_segment SevenScanAt12800) (from_segment SevenScanAt12928)) (Covers.join (from_segment SevenScanAt13056) (from_segment SevenScanAt13184)))) (Covers.join (Covers.join (Covers.join (from_segment SevenScanAt13312) (from_segment SevenScanAt13440)) (Covers.join (from_segment SevenScanAt13568) (from_segment SevenScanAt13696))) (Covers.join (Covers.join (from_segment SevenScanAt13824) (from_segment SevenScanAt13952)) (Covers.join (from_segment SevenScanAt14080) (from_segment SevenScanAt14208)))))

end Plaquette.Seven.Trial
