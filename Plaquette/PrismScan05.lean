module

public import Plaquette.PrismData

/-! Closed row checks on disjoint intervals. -/
@[expose] public section
namespace Plaquette.Seven.Prism.Data
set_option maxRecDepth 4096
set_option maxHeartbeats 16000000
theorem PrismScanAt5120 : segment (window pair) 5120 64 = true := by decide +kernel
theorem PrismScanAt5184 : segment (window pair) 5184 64 = true := by decide +kernel
theorem PrismScanAt5248 : segment (window pair) 5248 64 = true := by decide +kernel
theorem PrismScanAt5312 : segment (window pair) 5312 64 = true := by decide +kernel
theorem PrismScanAt5376 : segment (window pair) 5376 64 = true := by decide +kernel
theorem PrismScanAt5440 : segment (window pair) 5440 64 = true := by decide +kernel
theorem PrismScanAt5504 : segment (window pair) 5504 64 = true := by decide +kernel
theorem PrismScanAt5568 : segment (window pair) 5568 64 = true := by decide +kernel
theorem PrismScanAt5632 : segment (window pair) 5632 64 = true := by decide +kernel
theorem PrismScanAt5696 : segment (window pair) 5696 64 = true := by decide +kernel
theorem PrismScanAt5760 : segment (window pair) 5760 64 = true := by decide +kernel
theorem PrismScanAt5824 : segment (window pair) 5824 64 = true := by decide +kernel
theorem PrismScanAt5888 : segment (window pair) 5888 64 = true := by decide +kernel
theorem PrismScanAt5952 : segment (window pair) 5952 64 = true := by decide +kernel
theorem PrismScanAt6016 : segment (window pair) 6016 64 = true := by decide +kernel
theorem PrismScanAt6080 : segment (window pair) 6080 64 = true := by decide +kernel

theorem PrismScanBlock5 : Covers (window pair) 5120 6144 :=
  (Covers.join (Covers.join (Covers.join (Covers.join (from_segment PrismScanAt5120) (from_segment PrismScanAt5184)) (Covers.join (from_segment PrismScanAt5248) (from_segment PrismScanAt5312))) (Covers.join (Covers.join (from_segment PrismScanAt5376) (from_segment PrismScanAt5440)) (Covers.join (from_segment PrismScanAt5504) (from_segment PrismScanAt5568)))) (Covers.join (Covers.join (Covers.join (from_segment PrismScanAt5632) (from_segment PrismScanAt5696)) (Covers.join (from_segment PrismScanAt5760) (from_segment PrismScanAt5824))) (Covers.join (Covers.join (from_segment PrismScanAt5888) (from_segment PrismScanAt5952)) (Covers.join (from_segment PrismScanAt6016) (from_segment PrismScanAt6080)))))

end Plaquette.Seven.Prism.Data
