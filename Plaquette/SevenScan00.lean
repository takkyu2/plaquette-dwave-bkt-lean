module

public import Plaquette.SevenProbe

/-! Closed row checks on disjoint intervals. -/
@[expose] public section
namespace Plaquette.Seven.Trial
set_option maxRecDepth 4096
set_option maxHeartbeats 16000000
theorem SevenScanAt0 : segment (stable sample) 0 128 = true := by decide +kernel
theorem SevenScanAt128 : segment (stable sample) 128 128 = true := by decide +kernel
theorem SevenScanAt256 : segment (stable sample) 256 128 = true := by decide +kernel
theorem SevenScanAt384 : segment (stable sample) 384 128 = true := by decide +kernel
theorem SevenScanAt512 : segment (stable sample) 512 128 = true := by decide +kernel
theorem SevenScanAt640 : segment (stable sample) 640 128 = true := by decide +kernel
theorem SevenScanAt768 : segment (stable sample) 768 128 = true := by decide +kernel
theorem SevenScanAt896 : segment (stable sample) 896 128 = true := by decide +kernel
theorem SevenScanAt1024 : segment (stable sample) 1024 128 = true := by decide +kernel
theorem SevenScanAt1152 : segment (stable sample) 1152 128 = true := by decide +kernel
theorem SevenScanAt1280 : segment (stable sample) 1280 128 = true := by decide +kernel
theorem SevenScanAt1408 : segment (stable sample) 1408 128 = true := by decide +kernel
theorem SevenScanAt1536 : segment (stable sample) 1536 128 = true := by decide +kernel
theorem SevenScanAt1664 : segment (stable sample) 1664 128 = true := by decide +kernel
theorem SevenScanAt1792 : segment (stable sample) 1792 128 = true := by decide +kernel
theorem SevenScanAt1920 : segment (stable sample) 1920 128 = true := by decide +kernel

theorem SevenScanBlock0 : Covers (stable sample) 0 2048 :=
  (Covers.join (Covers.join (Covers.join (Covers.join (from_segment SevenScanAt0) (from_segment SevenScanAt128)) (Covers.join (from_segment SevenScanAt256) (from_segment SevenScanAt384))) (Covers.join (Covers.join (from_segment SevenScanAt512) (from_segment SevenScanAt640)) (Covers.join (from_segment SevenScanAt768) (from_segment SevenScanAt896)))) (Covers.join (Covers.join (Covers.join (from_segment SevenScanAt1024) (from_segment SevenScanAt1152)) (Covers.join (from_segment SevenScanAt1280) (from_segment SevenScanAt1408))) (Covers.join (Covers.join (from_segment SevenScanAt1536) (from_segment SevenScanAt1664)) (Covers.join (from_segment SevenScanAt1792) (from_segment SevenScanAt1920)))))

end Plaquette.Seven.Trial
