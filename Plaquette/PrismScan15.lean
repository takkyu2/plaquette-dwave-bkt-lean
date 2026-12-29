module

public import Plaquette.PrismData

/-! Closed row checks on disjoint intervals. -/
@[expose] public section
namespace Plaquette.Seven.Prism.Data
set_option maxRecDepth 4096
set_option maxHeartbeats 16000000
theorem PrismScanAt15360 : segment (window pair) 15360 64 = true := by decide +kernel
theorem PrismScanAt15424 : segment (window pair) 15424 64 = true := by decide +kernel
theorem PrismScanAt15488 : segment (window pair) 15488 64 = true := by decide +kernel
theorem PrismScanAt15552 : segment (window pair) 15552 64 = true := by decide +kernel
theorem PrismScanAt15616 : segment (window pair) 15616 64 = true := by decide +kernel
theorem PrismScanAt15680 : segment (window pair) 15680 64 = true := by decide +kernel
theorem PrismScanAt15744 : segment (window pair) 15744 64 = true := by decide +kernel
theorem PrismScanAt15808 : segment (window pair) 15808 64 = true := by decide +kernel
theorem PrismScanAt15872 : segment (window pair) 15872 64 = true := by decide +kernel
theorem PrismScanAt15936 : segment (window pair) 15936 64 = true := by decide +kernel
theorem PrismScanAt16000 : segment (window pair) 16000 64 = true := by decide +kernel
theorem PrismScanAt16064 : segment (window pair) 16064 64 = true := by decide +kernel
theorem PrismScanAt16128 : segment (window pair) 16128 64 = true := by decide +kernel
theorem PrismScanAt16192 : segment (window pair) 16192 64 = true := by decide +kernel
theorem PrismScanAt16256 : segment (window pair) 16256 64 = true := by decide +kernel
theorem PrismScanAt16320 : segment (window pair) 16320 64 = true := by decide +kernel

theorem PrismScanBlock15 : Covers (window pair) 15360 16384 :=
  (Covers.join (Covers.join (Covers.join (Covers.join (from_segment PrismScanAt15360) (from_segment PrismScanAt15424)) (Covers.join (from_segment PrismScanAt15488) (from_segment PrismScanAt15552))) (Covers.join (Covers.join (from_segment PrismScanAt15616) (from_segment PrismScanAt15680)) (Covers.join (from_segment PrismScanAt15744) (from_segment PrismScanAt15808)))) (Covers.join (Covers.join (Covers.join (from_segment PrismScanAt15872) (from_segment PrismScanAt15936)) (Covers.join (from_segment PrismScanAt16000) (from_segment PrismScanAt16064))) (Covers.join (Covers.join (from_segment PrismScanAt16128) (from_segment PrismScanAt16192)) (Covers.join (from_segment PrismScanAt16256) (from_segment PrismScanAt16320)))))

end Plaquette.Seven.Prism.Data
