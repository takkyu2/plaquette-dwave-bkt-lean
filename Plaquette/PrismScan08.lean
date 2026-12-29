module

public import Plaquette.PrismData

/-! Closed row checks on disjoint intervals. -/
@[expose] public section
namespace Plaquette.Seven.Prism.Data
set_option maxRecDepth 4096
set_option maxHeartbeats 16000000
theorem PrismScanAt8192 : segment (window pair) 8192 64 = true := by decide +kernel
theorem PrismScanAt8256 : segment (window pair) 8256 64 = true := by decide +kernel
theorem PrismScanAt8320 : segment (window pair) 8320 64 = true := by decide +kernel
theorem PrismScanAt8384 : segment (window pair) 8384 64 = true := by decide +kernel
theorem PrismScanAt8448 : segment (window pair) 8448 64 = true := by decide +kernel
theorem PrismScanAt8512 : segment (window pair) 8512 64 = true := by decide +kernel
theorem PrismScanAt8576 : segment (window pair) 8576 64 = true := by decide +kernel
theorem PrismScanAt8640 : segment (window pair) 8640 64 = true := by decide +kernel
theorem PrismScanAt8704 : segment (window pair) 8704 64 = true := by decide +kernel
theorem PrismScanAt8768 : segment (window pair) 8768 64 = true := by decide +kernel
theorem PrismScanAt8832 : segment (window pair) 8832 64 = true := by decide +kernel
theorem PrismScanAt8896 : segment (window pair) 8896 64 = true := by decide +kernel
theorem PrismScanAt8960 : segment (window pair) 8960 64 = true := by decide +kernel
theorem PrismScanAt9024 : segment (window pair) 9024 64 = true := by decide +kernel
theorem PrismScanAt9088 : segment (window pair) 9088 64 = true := by decide +kernel
theorem PrismScanAt9152 : segment (window pair) 9152 64 = true := by decide +kernel

theorem PrismScanBlock8 : Covers (window pair) 8192 9216 :=
  (Covers.join (Covers.join (Covers.join (Covers.join (from_segment PrismScanAt8192) (from_segment PrismScanAt8256)) (Covers.join (from_segment PrismScanAt8320) (from_segment PrismScanAt8384))) (Covers.join (Covers.join (from_segment PrismScanAt8448) (from_segment PrismScanAt8512)) (Covers.join (from_segment PrismScanAt8576) (from_segment PrismScanAt8640)))) (Covers.join (Covers.join (Covers.join (from_segment PrismScanAt8704) (from_segment PrismScanAt8768)) (Covers.join (from_segment PrismScanAt8832) (from_segment PrismScanAt8896))) (Covers.join (Covers.join (from_segment PrismScanAt8960) (from_segment PrismScanAt9024)) (Covers.join (from_segment PrismScanAt9088) (from_segment PrismScanAt9152)))))

end Plaquette.Seven.Prism.Data
