module

public import Plaquette.PrismData

/-! Closed row checks on disjoint intervals. -/
@[expose] public section
namespace Plaquette.Seven.Prism.Data
set_option maxRecDepth 4096
set_option maxHeartbeats 16000000
theorem PrismScanAt12288 : segment (window pair) 12288 64 = true := by decide +kernel
theorem PrismScanAt12352 : segment (window pair) 12352 64 = true := by decide +kernel
theorem PrismScanAt12416 : segment (window pair) 12416 64 = true := by decide +kernel
theorem PrismScanAt12480 : segment (window pair) 12480 64 = true := by decide +kernel
theorem PrismScanAt12544 : segment (window pair) 12544 64 = true := by decide +kernel
theorem PrismScanAt12608 : segment (window pair) 12608 64 = true := by decide +kernel
theorem PrismScanAt12672 : segment (window pair) 12672 64 = true := by decide +kernel
theorem PrismScanAt12736 : segment (window pair) 12736 64 = true := by decide +kernel
theorem PrismScanAt12800 : segment (window pair) 12800 64 = true := by decide +kernel
theorem PrismScanAt12864 : segment (window pair) 12864 64 = true := by decide +kernel
theorem PrismScanAt12928 : segment (window pair) 12928 64 = true := by decide +kernel
theorem PrismScanAt12992 : segment (window pair) 12992 64 = true := by decide +kernel
theorem PrismScanAt13056 : segment (window pair) 13056 64 = true := by decide +kernel
theorem PrismScanAt13120 : segment (window pair) 13120 64 = true := by decide +kernel
theorem PrismScanAt13184 : segment (window pair) 13184 64 = true := by decide +kernel
theorem PrismScanAt13248 : segment (window pair) 13248 64 = true := by decide +kernel

theorem PrismScanBlock12 : Covers (window pair) 12288 13312 :=
  (Covers.join (Covers.join (Covers.join (Covers.join (from_segment PrismScanAt12288) (from_segment PrismScanAt12352)) (Covers.join (from_segment PrismScanAt12416) (from_segment PrismScanAt12480))) (Covers.join (Covers.join (from_segment PrismScanAt12544) (from_segment PrismScanAt12608)) (Covers.join (from_segment PrismScanAt12672) (from_segment PrismScanAt12736)))) (Covers.join (Covers.join (Covers.join (from_segment PrismScanAt12800) (from_segment PrismScanAt12864)) (Covers.join (from_segment PrismScanAt12928) (from_segment PrismScanAt12992))) (Covers.join (Covers.join (from_segment PrismScanAt13056) (from_segment PrismScanAt13120)) (Covers.join (from_segment PrismScanAt13184) (from_segment PrismScanAt13248)))))

end Plaquette.Seven.Prism.Data
