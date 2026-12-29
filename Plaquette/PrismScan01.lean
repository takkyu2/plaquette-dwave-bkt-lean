module

public import Plaquette.PrismData

/-! Closed row checks on disjoint intervals. -/
@[expose] public section
namespace Plaquette.Seven.Prism.Data
set_option maxRecDepth 4096
set_option maxHeartbeats 16000000
theorem PrismScanAt1024 : segment (window pair) 1024 64 = true := by decide +kernel
theorem PrismScanAt1088 : segment (window pair) 1088 64 = true := by decide +kernel
theorem PrismScanAt1152 : segment (window pair) 1152 64 = true := by decide +kernel
theorem PrismScanAt1216 : segment (window pair) 1216 64 = true := by decide +kernel
theorem PrismScanAt1280 : segment (window pair) 1280 64 = true := by decide +kernel
theorem PrismScanAt1344 : segment (window pair) 1344 64 = true := by decide +kernel
theorem PrismScanAt1408 : segment (window pair) 1408 64 = true := by decide +kernel
theorem PrismScanAt1472 : segment (window pair) 1472 64 = true := by decide +kernel
theorem PrismScanAt1536 : segment (window pair) 1536 64 = true := by decide +kernel
theorem PrismScanAt1600 : segment (window pair) 1600 64 = true := by decide +kernel
theorem PrismScanAt1664 : segment (window pair) 1664 64 = true := by decide +kernel
theorem PrismScanAt1728 : segment (window pair) 1728 64 = true := by decide +kernel
theorem PrismScanAt1792 : segment (window pair) 1792 64 = true := by decide +kernel
theorem PrismScanAt1856 : segment (window pair) 1856 64 = true := by decide +kernel
theorem PrismScanAt1920 : segment (window pair) 1920 64 = true := by decide +kernel
theorem PrismScanAt1984 : segment (window pair) 1984 64 = true := by decide +kernel

theorem PrismScanBlock1 : Covers (window pair) 1024 2048 :=
  (Covers.join (Covers.join (Covers.join (Covers.join (from_segment PrismScanAt1024) (from_segment PrismScanAt1088)) (Covers.join (from_segment PrismScanAt1152) (from_segment PrismScanAt1216))) (Covers.join (Covers.join (from_segment PrismScanAt1280) (from_segment PrismScanAt1344)) (Covers.join (from_segment PrismScanAt1408) (from_segment PrismScanAt1472)))) (Covers.join (Covers.join (Covers.join (from_segment PrismScanAt1536) (from_segment PrismScanAt1600)) (Covers.join (from_segment PrismScanAt1664) (from_segment PrismScanAt1728))) (Covers.join (Covers.join (from_segment PrismScanAt1792) (from_segment PrismScanAt1856)) (Covers.join (from_segment PrismScanAt1920) (from_segment PrismScanAt1984)))))

end Plaquette.Seven.Prism.Data
