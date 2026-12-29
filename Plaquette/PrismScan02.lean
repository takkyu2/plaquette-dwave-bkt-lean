module

public import Plaquette.PrismData

/-! Closed row checks on disjoint intervals. -/
@[expose] public section
namespace Plaquette.Seven.Prism.Data
set_option maxRecDepth 4096
set_option maxHeartbeats 16000000
theorem PrismScanAt2048 : segment (window pair) 2048 64 = true := by decide +kernel
theorem PrismScanAt2112 : segment (window pair) 2112 64 = true := by decide +kernel
theorem PrismScanAt2176 : segment (window pair) 2176 64 = true := by decide +kernel
theorem PrismScanAt2240 : segment (window pair) 2240 64 = true := by decide +kernel
theorem PrismScanAt2304 : segment (window pair) 2304 64 = true := by decide +kernel
theorem PrismScanAt2368 : segment (window pair) 2368 64 = true := by decide +kernel
theorem PrismScanAt2432 : segment (window pair) 2432 64 = true := by decide +kernel
theorem PrismScanAt2496 : segment (window pair) 2496 64 = true := by decide +kernel
theorem PrismScanAt2560 : segment (window pair) 2560 64 = true := by decide +kernel
theorem PrismScanAt2624 : segment (window pair) 2624 64 = true := by decide +kernel
theorem PrismScanAt2688 : segment (window pair) 2688 64 = true := by decide +kernel
theorem PrismScanAt2752 : segment (window pair) 2752 64 = true := by decide +kernel
theorem PrismScanAt2816 : segment (window pair) 2816 64 = true := by decide +kernel
theorem PrismScanAt2880 : segment (window pair) 2880 64 = true := by decide +kernel
theorem PrismScanAt2944 : segment (window pair) 2944 64 = true := by decide +kernel
theorem PrismScanAt3008 : segment (window pair) 3008 64 = true := by decide +kernel

theorem PrismScanBlock2 : Covers (window pair) 2048 3072 :=
  (Covers.join (Covers.join (Covers.join (Covers.join (from_segment PrismScanAt2048) (from_segment PrismScanAt2112)) (Covers.join (from_segment PrismScanAt2176) (from_segment PrismScanAt2240))) (Covers.join (Covers.join (from_segment PrismScanAt2304) (from_segment PrismScanAt2368)) (Covers.join (from_segment PrismScanAt2432) (from_segment PrismScanAt2496)))) (Covers.join (Covers.join (Covers.join (from_segment PrismScanAt2560) (from_segment PrismScanAt2624)) (Covers.join (from_segment PrismScanAt2688) (from_segment PrismScanAt2752))) (Covers.join (Covers.join (from_segment PrismScanAt2816) (from_segment PrismScanAt2880)) (Covers.join (from_segment PrismScanAt2944) (from_segment PrismScanAt3008)))))

end Plaquette.Seven.Prism.Data
