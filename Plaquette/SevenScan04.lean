module

public import Plaquette.SevenProbe

/-! Closed row checks on disjoint intervals. -/
@[expose] public section
namespace Plaquette.Seven.Trial
set_option maxRecDepth 4096
set_option maxHeartbeats 16000000
theorem SevenScanAt8192 : segment (stable sample) 8192 128 = true := by decide +kernel
theorem SevenScanAt8320 : segment (stable sample) 8320 128 = true := by decide +kernel
theorem SevenScanAt8448 : segment (stable sample) 8448 128 = true := by decide +kernel
theorem SevenScanAt8576 : segment (stable sample) 8576 128 = true := by decide +kernel
theorem SevenScanAt8704 : segment (stable sample) 8704 128 = true := by decide +kernel
theorem SevenScanAt8832 : segment (stable sample) 8832 128 = true := by decide +kernel
theorem SevenScanAt8960 : segment (stable sample) 8960 128 = true := by decide +kernel
theorem SevenScanAt9088 : segment (stable sample) 9088 128 = true := by decide +kernel
theorem SevenScanAt9216 : segment (stable sample) 9216 128 = true := by decide +kernel
theorem SevenScanAt9344 : segment (stable sample) 9344 128 = true := by decide +kernel
theorem SevenScanAt9472 : segment (stable sample) 9472 128 = true := by decide +kernel
theorem SevenScanAt9600 : segment (stable sample) 9600 128 = true := by decide +kernel
theorem SevenScanAt9728 : segment (stable sample) 9728 128 = true := by decide +kernel
theorem SevenScanAt9856 : segment (stable sample) 9856 128 = true := by decide +kernel
theorem SevenScanAt9984 : segment (stable sample) 9984 128 = true := by decide +kernel
theorem SevenScanAt10112 : segment (stable sample) 10112 128 = true := by decide +kernel

theorem SevenScanBlock4 : Covers (stable sample) 8192 10240 :=
  (Covers.join (Covers.join (Covers.join (Covers.join (from_segment SevenScanAt8192) (from_segment SevenScanAt8320)) (Covers.join (from_segment SevenScanAt8448) (from_segment SevenScanAt8576))) (Covers.join (Covers.join (from_segment SevenScanAt8704) (from_segment SevenScanAt8832)) (Covers.join (from_segment SevenScanAt8960) (from_segment SevenScanAt9088)))) (Covers.join (Covers.join (Covers.join (from_segment SevenScanAt9216) (from_segment SevenScanAt9344)) (Covers.join (from_segment SevenScanAt9472) (from_segment SevenScanAt9600))) (Covers.join (Covers.join (from_segment SevenScanAt9728) (from_segment SevenScanAt9856)) (Covers.join (from_segment SevenScanAt9984) (from_segment SevenScanAt10112)))))

end Plaquette.Seven.Trial
