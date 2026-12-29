module

public import Plaquette.SevenProbe

/-! Closed row checks on disjoint intervals. -/
@[expose] public section
namespace Plaquette.Seven.Trial
set_option maxRecDepth 4096
set_option maxHeartbeats 16000000
theorem SevenScanAt14336 : segment (stable sample) 14336 128 = true := by decide +kernel
theorem SevenScanAt14464 : segment (stable sample) 14464 128 = true := by decide +kernel
theorem SevenScanAt14592 : segment (stable sample) 14592 128 = true := by decide +kernel
theorem SevenScanAt14720 : segment (stable sample) 14720 128 = true := by decide +kernel
theorem SevenScanAt14848 : segment (stable sample) 14848 128 = true := by decide +kernel
theorem SevenScanAt14976 : segment (stable sample) 14976 128 = true := by decide +kernel
theorem SevenScanAt15104 : segment (stable sample) 15104 128 = true := by decide +kernel
theorem SevenScanAt15232 : segment (stable sample) 15232 128 = true := by decide +kernel
theorem SevenScanAt15360 : segment (stable sample) 15360 128 = true := by decide +kernel
theorem SevenScanAt15488 : segment (stable sample) 15488 128 = true := by decide +kernel
theorem SevenScanAt15616 : segment (stable sample) 15616 128 = true := by decide +kernel
theorem SevenScanAt15744 : segment (stable sample) 15744 128 = true := by decide +kernel
theorem SevenScanAt15872 : segment (stable sample) 15872 128 = true := by decide +kernel
theorem SevenScanAt16000 : segment (stable sample) 16000 128 = true := by decide +kernel
theorem SevenScanAt16128 : segment (stable sample) 16128 128 = true := by decide +kernel
theorem SevenScanAt16256 : segment (stable sample) 16256 128 = true := by decide +kernel

theorem SevenScanBlock7 : Covers (stable sample) 14336 16384 :=
  (Covers.join (Covers.join (Covers.join (Covers.join (from_segment SevenScanAt14336) (from_segment SevenScanAt14464)) (Covers.join (from_segment SevenScanAt14592) (from_segment SevenScanAt14720))) (Covers.join (Covers.join (from_segment SevenScanAt14848) (from_segment SevenScanAt14976)) (Covers.join (from_segment SevenScanAt15104) (from_segment SevenScanAt15232)))) (Covers.join (Covers.join (Covers.join (from_segment SevenScanAt15360) (from_segment SevenScanAt15488)) (Covers.join (from_segment SevenScanAt15616) (from_segment SevenScanAt15744))) (Covers.join (Covers.join (from_segment SevenScanAt15872) (from_segment SevenScanAt16000)) (Covers.join (from_segment SevenScanAt16128) (from_segment SevenScanAt16256)))))

end Plaquette.Seven.Trial
