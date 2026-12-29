module

public import Plaquette.SevenProbe

/-! Closed row checks on disjoint intervals. -/
@[expose] public section
namespace Plaquette.Seven.Trial
set_option maxRecDepth 4096
set_option maxHeartbeats 16000000
theorem SevenScanAt10240 : segment (stable sample) 10240 128 = true := by decide +kernel
theorem SevenScanAt10368 : segment (stable sample) 10368 128 = true := by decide +kernel
theorem SevenScanAt10496 : segment (stable sample) 10496 128 = true := by decide +kernel
theorem SevenScanAt10624 : segment (stable sample) 10624 128 = true := by decide +kernel
theorem SevenScanAt10752 : segment (stable sample) 10752 128 = true := by decide +kernel
theorem SevenScanAt10880 : segment (stable sample) 10880 128 = true := by decide +kernel
theorem SevenScanAt11008 : segment (stable sample) 11008 128 = true := by decide +kernel
theorem SevenScanAt11136 : segment (stable sample) 11136 128 = true := by decide +kernel
theorem SevenScanAt11264 : segment (stable sample) 11264 128 = true := by decide +kernel
theorem SevenScanAt11392 : segment (stable sample) 11392 128 = true := by decide +kernel
theorem SevenScanAt11520 : segment (stable sample) 11520 128 = true := by decide +kernel
theorem SevenScanAt11648 : segment (stable sample) 11648 128 = true := by decide +kernel
theorem SevenScanAt11776 : segment (stable sample) 11776 128 = true := by decide +kernel
theorem SevenScanAt11904 : segment (stable sample) 11904 128 = true := by decide +kernel
theorem SevenScanAt12032 : segment (stable sample) 12032 128 = true := by decide +kernel
theorem SevenScanAt12160 : segment (stable sample) 12160 128 = true := by decide +kernel

theorem SevenScanBlock5 : Covers (stable sample) 10240 12288 :=
  (Covers.join (Covers.join (Covers.join (Covers.join (from_segment SevenScanAt10240) (from_segment SevenScanAt10368)) (Covers.join (from_segment SevenScanAt10496) (from_segment SevenScanAt10624))) (Covers.join (Covers.join (from_segment SevenScanAt10752) (from_segment SevenScanAt10880)) (Covers.join (from_segment SevenScanAt11008) (from_segment SevenScanAt11136)))) (Covers.join (Covers.join (Covers.join (from_segment SevenScanAt11264) (from_segment SevenScanAt11392)) (Covers.join (from_segment SevenScanAt11520) (from_segment SevenScanAt11648))) (Covers.join (Covers.join (from_segment SevenScanAt11776) (from_segment SevenScanAt11904)) (Covers.join (from_segment SevenScanAt12032) (from_segment SevenScanAt12160)))))

end Plaquette.Seven.Trial
