module

public import Plaquette.PrismData

/-! Closed row checks on disjoint intervals. -/
@[expose] public section
namespace Plaquette.Seven.Prism.Data
set_option maxRecDepth 4096
set_option maxHeartbeats 16000000
theorem PrismScanAt6144 : segment (window pair) 6144 64 = true := by decide +kernel
theorem PrismScanAt6208 : segment (window pair) 6208 64 = true := by decide +kernel
theorem PrismScanAt6272 : segment (window pair) 6272 64 = true := by decide +kernel
theorem PrismScanAt6336 : segment (window pair) 6336 64 = true := by decide +kernel
theorem PrismScanAt6400 : segment (window pair) 6400 64 = true := by decide +kernel
theorem PrismScanAt6464 : segment (window pair) 6464 64 = true := by decide +kernel
theorem PrismScanAt6528 : segment (window pair) 6528 64 = true := by decide +kernel
theorem PrismScanAt6592 : segment (window pair) 6592 64 = true := by decide +kernel
theorem PrismScanAt6656 : segment (window pair) 6656 64 = true := by decide +kernel
theorem PrismScanAt6720 : segment (window pair) 6720 64 = true := by decide +kernel
theorem PrismScanAt6784 : segment (window pair) 6784 64 = true := by decide +kernel
theorem PrismScanAt6848 : segment (window pair) 6848 64 = true := by decide +kernel
theorem PrismScanAt6912 : segment (window pair) 6912 64 = true := by decide +kernel
theorem PrismScanAt6976 : segment (window pair) 6976 64 = true := by decide +kernel
theorem PrismScanAt7040 : segment (window pair) 7040 64 = true := by decide +kernel
theorem PrismScanAt7104 : segment (window pair) 7104 64 = true := by decide +kernel

theorem PrismScanBlock6 : Covers (window pair) 6144 7168 :=
  (Covers.join (Covers.join (Covers.join (Covers.join (from_segment PrismScanAt6144) (from_segment PrismScanAt6208)) (Covers.join (from_segment PrismScanAt6272) (from_segment PrismScanAt6336))) (Covers.join (Covers.join (from_segment PrismScanAt6400) (from_segment PrismScanAt6464)) (Covers.join (from_segment PrismScanAt6528) (from_segment PrismScanAt6592)))) (Covers.join (Covers.join (Covers.join (from_segment PrismScanAt6656) (from_segment PrismScanAt6720)) (Covers.join (from_segment PrismScanAt6784) (from_segment PrismScanAt6848))) (Covers.join (Covers.join (from_segment PrismScanAt6912) (from_segment PrismScanAt6976)) (Covers.join (from_segment PrismScanAt7040) (from_segment PrismScanAt7104)))))

end Plaquette.Seven.Prism.Data
