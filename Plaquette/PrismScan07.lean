module

public import Plaquette.PrismData

/-! Closed row checks on disjoint intervals. -/
@[expose] public section
namespace Plaquette.Seven.Prism.Data
set_option maxRecDepth 4096
set_option maxHeartbeats 16000000
theorem PrismScanAt7168 : segment (window pair) 7168 64 = true := by decide +kernel
theorem PrismScanAt7232 : segment (window pair) 7232 64 = true := by decide +kernel
theorem PrismScanAt7296 : segment (window pair) 7296 64 = true := by decide +kernel
theorem PrismScanAt7360 : segment (window pair) 7360 64 = true := by decide +kernel
theorem PrismScanAt7424 : segment (window pair) 7424 64 = true := by decide +kernel
theorem PrismScanAt7488 : segment (window pair) 7488 64 = true := by decide +kernel
theorem PrismScanAt7552 : segment (window pair) 7552 64 = true := by decide +kernel
theorem PrismScanAt7616 : segment (window pair) 7616 64 = true := by decide +kernel
theorem PrismScanAt7680 : segment (window pair) 7680 64 = true := by decide +kernel
theorem PrismScanAt7744 : segment (window pair) 7744 64 = true := by decide +kernel
theorem PrismScanAt7808 : segment (window pair) 7808 64 = true := by decide +kernel
theorem PrismScanAt7872 : segment (window pair) 7872 64 = true := by decide +kernel
theorem PrismScanAt7936 : segment (window pair) 7936 64 = true := by decide +kernel
theorem PrismScanAt8000 : segment (window pair) 8000 64 = true := by decide +kernel
theorem PrismScanAt8064 : segment (window pair) 8064 64 = true := by decide +kernel
theorem PrismScanAt8128 : segment (window pair) 8128 64 = true := by decide +kernel

theorem PrismScanBlock7 : Covers (window pair) 7168 8192 :=
  (Covers.join (Covers.join (Covers.join (Covers.join (from_segment PrismScanAt7168) (from_segment PrismScanAt7232)) (Covers.join (from_segment PrismScanAt7296) (from_segment PrismScanAt7360))) (Covers.join (Covers.join (from_segment PrismScanAt7424) (from_segment PrismScanAt7488)) (Covers.join (from_segment PrismScanAt7552) (from_segment PrismScanAt7616)))) (Covers.join (Covers.join (Covers.join (from_segment PrismScanAt7680) (from_segment PrismScanAt7744)) (Covers.join (from_segment PrismScanAt7808) (from_segment PrismScanAt7872))) (Covers.join (Covers.join (from_segment PrismScanAt7936) (from_segment PrismScanAt8000)) (Covers.join (from_segment PrismScanAt8064) (from_segment PrismScanAt8128)))))

end Plaquette.Seven.Prism.Data
