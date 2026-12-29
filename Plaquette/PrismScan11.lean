module

public import Plaquette.PrismData

/-! Closed row checks on disjoint intervals. -/
@[expose] public section
namespace Plaquette.Seven.Prism.Data
set_option maxRecDepth 4096
set_option maxHeartbeats 16000000
theorem PrismScanAt11264 : segment (window pair) 11264 64 = true := by decide +kernel
theorem PrismScanAt11328 : segment (window pair) 11328 64 = true := by decide +kernel
theorem PrismScanAt11392 : segment (window pair) 11392 64 = true := by decide +kernel
theorem PrismScanAt11456 : segment (window pair) 11456 64 = true := by decide +kernel
theorem PrismScanAt11520 : segment (window pair) 11520 64 = true := by decide +kernel
theorem PrismScanAt11584 : segment (window pair) 11584 64 = true := by decide +kernel
theorem PrismScanAt11648 : segment (window pair) 11648 64 = true := by decide +kernel
theorem PrismScanAt11712 : segment (window pair) 11712 64 = true := by decide +kernel
theorem PrismScanAt11776 : segment (window pair) 11776 64 = true := by decide +kernel
theorem PrismScanAt11840 : segment (window pair) 11840 64 = true := by decide +kernel
theorem PrismScanAt11904 : segment (window pair) 11904 64 = true := by decide +kernel
theorem PrismScanAt11968 : segment (window pair) 11968 64 = true := by decide +kernel
theorem PrismScanAt12032 : segment (window pair) 12032 64 = true := by decide +kernel
theorem PrismScanAt12096 : segment (window pair) 12096 64 = true := by decide +kernel
theorem PrismScanAt12160 : segment (window pair) 12160 64 = true := by decide +kernel
theorem PrismScanAt12224 : segment (window pair) 12224 64 = true := by decide +kernel

theorem PrismScanBlock11 : Covers (window pair) 11264 12288 :=
  (Covers.join (Covers.join (Covers.join (Covers.join (from_segment PrismScanAt11264) (from_segment PrismScanAt11328)) (Covers.join (from_segment PrismScanAt11392) (from_segment PrismScanAt11456))) (Covers.join (Covers.join (from_segment PrismScanAt11520) (from_segment PrismScanAt11584)) (Covers.join (from_segment PrismScanAt11648) (from_segment PrismScanAt11712)))) (Covers.join (Covers.join (Covers.join (from_segment PrismScanAt11776) (from_segment PrismScanAt11840)) (Covers.join (from_segment PrismScanAt11904) (from_segment PrismScanAt11968))) (Covers.join (Covers.join (from_segment PrismScanAt12032) (from_segment PrismScanAt12096)) (Covers.join (from_segment PrismScanAt12160) (from_segment PrismScanAt12224)))))

end Plaquette.Seven.Prism.Data
