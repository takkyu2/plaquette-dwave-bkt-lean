module

public import Plaquette.PrismData

/-! Closed row checks on disjoint intervals. -/
@[expose] public section
namespace Plaquette.Seven.Prism.Data
set_option maxRecDepth 4096
set_option maxHeartbeats 16000000
theorem PrismScanAt4096 : segment (window pair) 4096 64 = true := by decide +kernel
theorem PrismScanAt4160 : segment (window pair) 4160 64 = true := by decide +kernel
theorem PrismScanAt4224 : segment (window pair) 4224 64 = true := by decide +kernel
theorem PrismScanAt4288 : segment (window pair) 4288 64 = true := by decide +kernel
theorem PrismScanAt4352 : segment (window pair) 4352 64 = true := by decide +kernel
theorem PrismScanAt4416 : segment (window pair) 4416 64 = true := by decide +kernel
theorem PrismScanAt4480 : segment (window pair) 4480 64 = true := by decide +kernel
theorem PrismScanAt4544 : segment (window pair) 4544 64 = true := by decide +kernel
theorem PrismScanAt4608 : segment (window pair) 4608 64 = true := by decide +kernel
theorem PrismScanAt4672 : segment (window pair) 4672 64 = true := by decide +kernel
theorem PrismScanAt4736 : segment (window pair) 4736 64 = true := by decide +kernel
theorem PrismScanAt4800 : segment (window pair) 4800 64 = true := by decide +kernel
theorem PrismScanAt4864 : segment (window pair) 4864 64 = true := by decide +kernel
theorem PrismScanAt4928 : segment (window pair) 4928 64 = true := by decide +kernel
theorem PrismScanAt4992 : segment (window pair) 4992 64 = true := by decide +kernel
theorem PrismScanAt5056 : segment (window pair) 5056 64 = true := by decide +kernel

theorem PrismScanBlock4 : Covers (window pair) 4096 5120 :=
  (Covers.join (Covers.join (Covers.join (Covers.join (from_segment PrismScanAt4096) (from_segment PrismScanAt4160)) (Covers.join (from_segment PrismScanAt4224) (from_segment PrismScanAt4288))) (Covers.join (Covers.join (from_segment PrismScanAt4352) (from_segment PrismScanAt4416)) (Covers.join (from_segment PrismScanAt4480) (from_segment PrismScanAt4544)))) (Covers.join (Covers.join (Covers.join (from_segment PrismScanAt4608) (from_segment PrismScanAt4672)) (Covers.join (from_segment PrismScanAt4736) (from_segment PrismScanAt4800))) (Covers.join (Covers.join (from_segment PrismScanAt4864) (from_segment PrismScanAt4928)) (Covers.join (from_segment PrismScanAt4992) (from_segment PrismScanAt5056)))))

end Plaquette.Seven.Prism.Data
