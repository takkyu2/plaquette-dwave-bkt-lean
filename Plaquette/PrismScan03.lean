module

public import Plaquette.PrismData

/-! Closed row checks on disjoint intervals. -/
@[expose] public section
namespace Plaquette.Seven.Prism.Data
set_option maxRecDepth 4096
set_option maxHeartbeats 16000000
theorem PrismScanAt3072 : segment (window pair) 3072 64 = true := by decide +kernel
theorem PrismScanAt3136 : segment (window pair) 3136 64 = true := by decide +kernel
theorem PrismScanAt3200 : segment (window pair) 3200 64 = true := by decide +kernel
theorem PrismScanAt3264 : segment (window pair) 3264 64 = true := by decide +kernel
theorem PrismScanAt3328 : segment (window pair) 3328 64 = true := by decide +kernel
theorem PrismScanAt3392 : segment (window pair) 3392 64 = true := by decide +kernel
theorem PrismScanAt3456 : segment (window pair) 3456 64 = true := by decide +kernel
theorem PrismScanAt3520 : segment (window pair) 3520 64 = true := by decide +kernel
theorem PrismScanAt3584 : segment (window pair) 3584 64 = true := by decide +kernel
theorem PrismScanAt3648 : segment (window pair) 3648 64 = true := by decide +kernel
theorem PrismScanAt3712 : segment (window pair) 3712 64 = true := by decide +kernel
theorem PrismScanAt3776 : segment (window pair) 3776 64 = true := by decide +kernel
theorem PrismScanAt3840 : segment (window pair) 3840 64 = true := by decide +kernel
theorem PrismScanAt3904 : segment (window pair) 3904 64 = true := by decide +kernel
theorem PrismScanAt3968 : segment (window pair) 3968 64 = true := by decide +kernel
theorem PrismScanAt4032 : segment (window pair) 4032 64 = true := by decide +kernel

theorem PrismScanBlock3 : Covers (window pair) 3072 4096 :=
  (Covers.join (Covers.join (Covers.join (Covers.join (from_segment PrismScanAt3072) (from_segment PrismScanAt3136)) (Covers.join (from_segment PrismScanAt3200) (from_segment PrismScanAt3264))) (Covers.join (Covers.join (from_segment PrismScanAt3328) (from_segment PrismScanAt3392)) (Covers.join (from_segment PrismScanAt3456) (from_segment PrismScanAt3520)))) (Covers.join (Covers.join (Covers.join (from_segment PrismScanAt3584) (from_segment PrismScanAt3648)) (Covers.join (from_segment PrismScanAt3712) (from_segment PrismScanAt3776))) (Covers.join (Covers.join (from_segment PrismScanAt3840) (from_segment PrismScanAt3904)) (Covers.join (from_segment PrismScanAt3968) (from_segment PrismScanAt4032)))))

end Plaquette.Seven.Prism.Data
