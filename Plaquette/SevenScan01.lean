module

public import Plaquette.SevenProbe

/-! Closed row checks on disjoint intervals. -/
@[expose] public section
namespace Plaquette.Seven.Trial
set_option maxRecDepth 4096
set_option maxHeartbeats 16000000
theorem SevenScanAt2048 : segment (stable sample) 2048 128 = true := by decide +kernel
theorem SevenScanAt2176 : segment (stable sample) 2176 128 = true := by decide +kernel
theorem SevenScanAt2304 : segment (stable sample) 2304 128 = true := by decide +kernel
theorem SevenScanAt2432 : segment (stable sample) 2432 128 = true := by decide +kernel
theorem SevenScanAt2560 : segment (stable sample) 2560 128 = true := by decide +kernel
theorem SevenScanAt2688 : segment (stable sample) 2688 128 = true := by decide +kernel
theorem SevenScanAt2816 : segment (stable sample) 2816 128 = true := by decide +kernel
theorem SevenScanAt2944 : segment (stable sample) 2944 128 = true := by decide +kernel
theorem SevenScanAt3072 : segment (stable sample) 3072 128 = true := by decide +kernel
theorem SevenScanAt3200 : segment (stable sample) 3200 128 = true := by decide +kernel
theorem SevenScanAt3328 : segment (stable sample) 3328 128 = true := by decide +kernel
theorem SevenScanAt3456 : segment (stable sample) 3456 128 = true := by decide +kernel
theorem SevenScanAt3584 : segment (stable sample) 3584 128 = true := by decide +kernel
theorem SevenScanAt3712 : segment (stable sample) 3712 128 = true := by decide +kernel
theorem SevenScanAt3840 : segment (stable sample) 3840 128 = true := by decide +kernel
theorem SevenScanAt3968 : segment (stable sample) 3968 128 = true := by decide +kernel

theorem SevenScanBlock1 : Covers (stable sample) 2048 4096 :=
  (Covers.join (Covers.join (Covers.join (Covers.join (from_segment SevenScanAt2048) (from_segment SevenScanAt2176)) (Covers.join (from_segment SevenScanAt2304) (from_segment SevenScanAt2432))) (Covers.join (Covers.join (from_segment SevenScanAt2560) (from_segment SevenScanAt2688)) (Covers.join (from_segment SevenScanAt2816) (from_segment SevenScanAt2944)))) (Covers.join (Covers.join (Covers.join (from_segment SevenScanAt3072) (from_segment SevenScanAt3200)) (Covers.join (from_segment SevenScanAt3328) (from_segment SevenScanAt3456))) (Covers.join (Covers.join (from_segment SevenScanAt3584) (from_segment SevenScanAt3712)) (Covers.join (from_segment SevenScanAt3840) (from_segment SevenScanAt3968)))))

end Plaquette.Seven.Trial
