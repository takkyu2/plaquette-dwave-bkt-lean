module

public import Plaquette.PrismData

/-! Closed row checks on disjoint intervals. -/
@[expose] public section
namespace Plaquette.Seven.Prism.Data
set_option maxRecDepth 4096
set_option maxHeartbeats 16000000
theorem PrismScanAt10240 : segment (window pair) 10240 64 = true := by decide +kernel
theorem PrismScanAt10304 : segment (window pair) 10304 64 = true := by decide +kernel
theorem PrismScanAt10368 : segment (window pair) 10368 64 = true := by decide +kernel
theorem PrismScanAt10432 : segment (window pair) 10432 64 = true := by decide +kernel
theorem PrismScanAt10496 : segment (window pair) 10496 64 = true := by decide +kernel
theorem PrismScanAt10560 : segment (window pair) 10560 64 = true := by decide +kernel
theorem PrismScanAt10624 : segment (window pair) 10624 64 = true := by decide +kernel
theorem PrismScanAt10688 : segment (window pair) 10688 64 = true := by decide +kernel
theorem PrismScanAt10752 : segment (window pair) 10752 64 = true := by decide +kernel
theorem PrismScanAt10816 : segment (window pair) 10816 64 = true := by decide +kernel
theorem PrismScanAt10880 : segment (window pair) 10880 64 = true := by decide +kernel
theorem PrismScanAt10944 : segment (window pair) 10944 64 = true := by decide +kernel
theorem PrismScanAt11008 : segment (window pair) 11008 64 = true := by decide +kernel
theorem PrismScanAt11072 : segment (window pair) 11072 64 = true := by decide +kernel
theorem PrismScanAt11136 : segment (window pair) 11136 64 = true := by decide +kernel
theorem PrismScanAt11200 : segment (window pair) 11200 64 = true := by decide +kernel

theorem PrismScanBlock10 : Covers (window pair) 10240 11264 :=
  (Covers.join (Covers.join (Covers.join (Covers.join (from_segment PrismScanAt10240) (from_segment PrismScanAt10304)) (Covers.join (from_segment PrismScanAt10368) (from_segment PrismScanAt10432))) (Covers.join (Covers.join (from_segment PrismScanAt10496) (from_segment PrismScanAt10560)) (Covers.join (from_segment PrismScanAt10624) (from_segment PrismScanAt10688)))) (Covers.join (Covers.join (Covers.join (from_segment PrismScanAt10752) (from_segment PrismScanAt10816)) (Covers.join (from_segment PrismScanAt10880) (from_segment PrismScanAt10944))) (Covers.join (Covers.join (from_segment PrismScanAt11008) (from_segment PrismScanAt11072)) (Covers.join (from_segment PrismScanAt11136) (from_segment PrismScanAt11200)))))

end Plaquette.Seven.Prism.Data
