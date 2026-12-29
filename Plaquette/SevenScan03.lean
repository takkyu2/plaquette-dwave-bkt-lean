module

public import Plaquette.SevenProbe

/-! Closed row checks on disjoint intervals. -/
@[expose] public section
namespace Plaquette.Seven.Trial
set_option maxRecDepth 4096
set_option maxHeartbeats 16000000
theorem SevenScanAt6144 : segment (stable sample) 6144 128 = true := by decide +kernel
theorem SevenScanAt6272 : segment (stable sample) 6272 128 = true := by decide +kernel
theorem SevenScanAt6400 : segment (stable sample) 6400 128 = true := by decide +kernel
theorem SevenScanAt6528 : segment (stable sample) 6528 128 = true := by decide +kernel
theorem SevenScanAt6656 : segment (stable sample) 6656 128 = true := by decide +kernel
theorem SevenScanAt6784 : segment (stable sample) 6784 128 = true := by decide +kernel
theorem SevenScanAt6912 : segment (stable sample) 6912 128 = true := by decide +kernel
theorem SevenScanAt7040 : segment (stable sample) 7040 128 = true := by decide +kernel
theorem SevenScanAt7168 : segment (stable sample) 7168 128 = true := by decide +kernel
theorem SevenScanAt7296 : segment (stable sample) 7296 128 = true := by decide +kernel
theorem SevenScanAt7424 : segment (stable sample) 7424 128 = true := by decide +kernel
theorem SevenScanAt7552 : segment (stable sample) 7552 128 = true := by decide +kernel
theorem SevenScanAt7680 : segment (stable sample) 7680 128 = true := by decide +kernel
theorem SevenScanAt7808 : segment (stable sample) 7808 128 = true := by decide +kernel
theorem SevenScanAt7936 : segment (stable sample) 7936 128 = true := by decide +kernel
theorem SevenScanAt8064 : segment (stable sample) 8064 128 = true := by decide +kernel

theorem SevenScanBlock3 : Covers (stable sample) 6144 8192 :=
  (Covers.join (Covers.join (Covers.join (Covers.join (from_segment SevenScanAt6144) (from_segment SevenScanAt6272)) (Covers.join (from_segment SevenScanAt6400) (from_segment SevenScanAt6528))) (Covers.join (Covers.join (from_segment SevenScanAt6656) (from_segment SevenScanAt6784)) (Covers.join (from_segment SevenScanAt6912) (from_segment SevenScanAt7040)))) (Covers.join (Covers.join (Covers.join (from_segment SevenScanAt7168) (from_segment SevenScanAt7296)) (Covers.join (from_segment SevenScanAt7424) (from_segment SevenScanAt7552))) (Covers.join (Covers.join (from_segment SevenScanAt7680) (from_segment SevenScanAt7808)) (Covers.join (from_segment SevenScanAt7936) (from_segment SevenScanAt8064)))))

end Plaquette.Seven.Trial
