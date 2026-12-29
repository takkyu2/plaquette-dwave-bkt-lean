module

public import Plaquette.PrismData

/-! Closed row checks on disjoint intervals. -/
@[expose] public section
namespace Plaquette.Seven.Prism.Data
set_option maxRecDepth 4096
set_option maxHeartbeats 16000000
theorem PrismScanAt13312 : segment (window pair) 13312 64 = true := by decide +kernel
theorem PrismScanAt13376 : segment (window pair) 13376 64 = true := by decide +kernel
theorem PrismScanAt13440 : segment (window pair) 13440 64 = true := by decide +kernel
theorem PrismScanAt13504 : segment (window pair) 13504 64 = true := by decide +kernel
theorem PrismScanAt13568 : segment (window pair) 13568 64 = true := by decide +kernel
theorem PrismScanAt13632 : segment (window pair) 13632 64 = true := by decide +kernel
theorem PrismScanAt13696 : segment (window pair) 13696 64 = true := by decide +kernel
theorem PrismScanAt13760 : segment (window pair) 13760 64 = true := by decide +kernel
theorem PrismScanAt13824 : segment (window pair) 13824 64 = true := by decide +kernel
theorem PrismScanAt13888 : segment (window pair) 13888 64 = true := by decide +kernel
theorem PrismScanAt13952 : segment (window pair) 13952 64 = true := by decide +kernel
theorem PrismScanAt14016 : segment (window pair) 14016 64 = true := by decide +kernel
theorem PrismScanAt14080 : segment (window pair) 14080 64 = true := by decide +kernel
theorem PrismScanAt14144 : segment (window pair) 14144 64 = true := by decide +kernel
theorem PrismScanAt14208 : segment (window pair) 14208 64 = true := by decide +kernel
theorem PrismScanAt14272 : segment (window pair) 14272 64 = true := by decide +kernel

theorem PrismScanBlock13 : Covers (window pair) 13312 14336 :=
  (Covers.join (Covers.join (Covers.join (Covers.join (from_segment PrismScanAt13312) (from_segment PrismScanAt13376)) (Covers.join (from_segment PrismScanAt13440) (from_segment PrismScanAt13504))) (Covers.join (Covers.join (from_segment PrismScanAt13568) (from_segment PrismScanAt13632)) (Covers.join (from_segment PrismScanAt13696) (from_segment PrismScanAt13760)))) (Covers.join (Covers.join (Covers.join (from_segment PrismScanAt13824) (from_segment PrismScanAt13888)) (Covers.join (from_segment PrismScanAt13952) (from_segment PrismScanAt14016))) (Covers.join (Covers.join (from_segment PrismScanAt14080) (from_segment PrismScanAt14144)) (Covers.join (from_segment PrismScanAt14208) (from_segment PrismScanAt14272)))))

end Plaquette.Seven.Prism.Data
