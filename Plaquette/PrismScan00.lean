module

public import Plaquette.PrismData

/-! Closed row checks on disjoint intervals. -/
@[expose] public section
namespace Plaquette.Seven.Prism.Data
set_option maxRecDepth 4096
set_option maxHeartbeats 16000000
theorem PrismScanAt0 : segment (window pair) 0 64 = true := by decide +kernel
theorem PrismScanAt64 : segment (window pair) 64 64 = true := by decide +kernel
theorem PrismScanAt128 : segment (window pair) 128 64 = true := by decide +kernel
theorem PrismScanAt192 : segment (window pair) 192 64 = true := by decide +kernel
theorem PrismScanAt256 : segment (window pair) 256 64 = true := by decide +kernel
theorem PrismScanAt320 : segment (window pair) 320 64 = true := by decide +kernel
theorem PrismScanAt384 : segment (window pair) 384 64 = true := by decide +kernel
theorem PrismScanAt448 : segment (window pair) 448 64 = true := by decide +kernel
theorem PrismScanAt512 : segment (window pair) 512 64 = true := by decide +kernel
theorem PrismScanAt576 : segment (window pair) 576 64 = true := by decide +kernel
theorem PrismScanAt640 : segment (window pair) 640 64 = true := by decide +kernel
theorem PrismScanAt704 : segment (window pair) 704 64 = true := by decide +kernel
theorem PrismScanAt768 : segment (window pair) 768 64 = true := by decide +kernel
theorem PrismScanAt832 : segment (window pair) 832 64 = true := by decide +kernel
theorem PrismScanAt896 : segment (window pair) 896 64 = true := by decide +kernel
theorem PrismScanAt960 : segment (window pair) 960 64 = true := by decide +kernel

theorem PrismScanBlock0 : Covers (window pair) 0 1024 :=
  (Covers.join (Covers.join (Covers.join (Covers.join (from_segment PrismScanAt0) (from_segment PrismScanAt64)) (Covers.join (from_segment PrismScanAt128) (from_segment PrismScanAt192))) (Covers.join (Covers.join (from_segment PrismScanAt256) (from_segment PrismScanAt320)) (Covers.join (from_segment PrismScanAt384) (from_segment PrismScanAt448)))) (Covers.join (Covers.join (Covers.join (from_segment PrismScanAt512) (from_segment PrismScanAt576)) (Covers.join (from_segment PrismScanAt640) (from_segment PrismScanAt704))) (Covers.join (Covers.join (from_segment PrismScanAt768) (from_segment PrismScanAt832)) (Covers.join (from_segment PrismScanAt896) (from_segment PrismScanAt960)))))

end Plaquette.Seven.Prism.Data
