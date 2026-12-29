module

public import Plaquette.SevenProbe

/-! Closed row checks on disjoint intervals. -/
@[expose] public section
namespace Plaquette.Seven.Trial
set_option maxRecDepth 4096
set_option maxHeartbeats 16000000
theorem SevenScanAt4096 : segment (stable sample) 4096 128 = true := by decide +kernel
theorem SevenScanAt4224 : segment (stable sample) 4224 128 = true := by decide +kernel
theorem SevenScanAt4352 : segment (stable sample) 4352 128 = true := by decide +kernel
theorem SevenScanAt4480 : segment (stable sample) 4480 128 = true := by decide +kernel
theorem SevenScanAt4608 : segment (stable sample) 4608 128 = true := by decide +kernel
theorem SevenScanAt4736 : segment (stable sample) 4736 128 = true := by decide +kernel
theorem SevenScanAt4864 : segment (stable sample) 4864 128 = true := by decide +kernel
theorem SevenScanAt4992 : segment (stable sample) 4992 128 = true := by decide +kernel
theorem SevenScanAt5120 : segment (stable sample) 5120 128 = true := by decide +kernel
theorem SevenScanAt5248 : segment (stable sample) 5248 128 = true := by decide +kernel
theorem SevenScanAt5376 : segment (stable sample) 5376 128 = true := by decide +kernel
theorem SevenScanAt5504 : segment (stable sample) 5504 128 = true := by decide +kernel
theorem SevenScanAt5632 : segment (stable sample) 5632 128 = true := by decide +kernel
theorem SevenScanAt5760 : segment (stable sample) 5760 128 = true := by decide +kernel
theorem SevenScanAt5888 : segment (stable sample) 5888 128 = true := by decide +kernel
theorem SevenScanAt6016 : segment (stable sample) 6016 128 = true := by decide +kernel

theorem SevenScanBlock2 : Covers (stable sample) 4096 6144 :=
  (Covers.join (Covers.join (Covers.join (Covers.join (from_segment SevenScanAt4096) (from_segment SevenScanAt4224)) (Covers.join (from_segment SevenScanAt4352) (from_segment SevenScanAt4480))) (Covers.join (Covers.join (from_segment SevenScanAt4608) (from_segment SevenScanAt4736)) (Covers.join (from_segment SevenScanAt4864) (from_segment SevenScanAt4992)))) (Covers.join (Covers.join (Covers.join (from_segment SevenScanAt5120) (from_segment SevenScanAt5248)) (Covers.join (from_segment SevenScanAt5376) (from_segment SevenScanAt5504))) (Covers.join (Covers.join (from_segment SevenScanAt5632) (from_segment SevenScanAt5760)) (Covers.join (from_segment SevenScanAt5888) (from_segment SevenScanAt6016)))))

end Plaquette.Seven.Trial
