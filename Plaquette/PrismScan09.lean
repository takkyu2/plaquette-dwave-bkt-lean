module

public import Plaquette.PrismData

/-! Closed row checks on disjoint intervals. -/
@[expose] public section
namespace Plaquette.Seven.Prism.Data
set_option maxRecDepth 4096
set_option maxHeartbeats 16000000
theorem PrismScanAt9216 : segment (window pair) 9216 64 = true := by decide +kernel
theorem PrismScanAt9280 : segment (window pair) 9280 64 = true := by decide +kernel
theorem PrismScanAt9344 : segment (window pair) 9344 64 = true := by decide +kernel
theorem PrismScanAt9408 : segment (window pair) 9408 64 = true := by decide +kernel
theorem PrismScanAt9472 : segment (window pair) 9472 64 = true := by decide +kernel
theorem PrismScanAt9536 : segment (window pair) 9536 64 = true := by decide +kernel
theorem PrismScanAt9600 : segment (window pair) 9600 64 = true := by decide +kernel
theorem PrismScanAt9664 : segment (window pair) 9664 64 = true := by decide +kernel
theorem PrismScanAt9728 : segment (window pair) 9728 64 = true := by decide +kernel
theorem PrismScanAt9792 : segment (window pair) 9792 64 = true := by decide +kernel
theorem PrismScanAt9856 : segment (window pair) 9856 64 = true := by decide +kernel
theorem PrismScanAt9920 : segment (window pair) 9920 64 = true := by decide +kernel
theorem PrismScanAt9984 : segment (window pair) 9984 64 = true := by decide +kernel
theorem PrismScanAt10048 : segment (window pair) 10048 64 = true := by decide +kernel
theorem PrismScanAt10112 : segment (window pair) 10112 64 = true := by decide +kernel
theorem PrismScanAt10176 : segment (window pair) 10176 64 = true := by decide +kernel

theorem PrismScanBlock9 : Covers (window pair) 9216 10240 :=
  (Covers.join (Covers.join (Covers.join (Covers.join (from_segment PrismScanAt9216) (from_segment PrismScanAt9280)) (Covers.join (from_segment PrismScanAt9344) (from_segment PrismScanAt9408))) (Covers.join (Covers.join (from_segment PrismScanAt9472) (from_segment PrismScanAt9536)) (Covers.join (from_segment PrismScanAt9600) (from_segment PrismScanAt9664)))) (Covers.join (Covers.join (Covers.join (from_segment PrismScanAt9728) (from_segment PrismScanAt9792)) (Covers.join (from_segment PrismScanAt9856) (from_segment PrismScanAt9920))) (Covers.join (Covers.join (from_segment PrismScanAt9984) (from_segment PrismScanAt10048)) (Covers.join (from_segment PrismScanAt10112) (from_segment PrismScanAt10176)))))

end Plaquette.Seven.Prism.Data
