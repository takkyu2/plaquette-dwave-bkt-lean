module

public import Plaquette.PrismData

/-! Closed row checks on disjoint intervals. -/
@[expose] public section
namespace Plaquette.Seven.Prism.Data
set_option maxRecDepth 4096
set_option maxHeartbeats 16000000
theorem PrismScanAt14336 : segment (window pair) 14336 64 = true := by decide +kernel
theorem PrismScanAt14400 : segment (window pair) 14400 64 = true := by decide +kernel
theorem PrismScanAt14464 : segment (window pair) 14464 64 = true := by decide +kernel
theorem PrismScanAt14528 : segment (window pair) 14528 64 = true := by decide +kernel
theorem PrismScanAt14592 : segment (window pair) 14592 64 = true := by decide +kernel
theorem PrismScanAt14656 : segment (window pair) 14656 64 = true := by decide +kernel
theorem PrismScanAt14720 : segment (window pair) 14720 64 = true := by decide +kernel
theorem PrismScanAt14784 : segment (window pair) 14784 64 = true := by decide +kernel
theorem PrismScanAt14848 : segment (window pair) 14848 64 = true := by decide +kernel
theorem PrismScanAt14912 : segment (window pair) 14912 64 = true := by decide +kernel
theorem PrismScanAt14976 : segment (window pair) 14976 64 = true := by decide +kernel
theorem PrismScanAt15040 : segment (window pair) 15040 64 = true := by decide +kernel
theorem PrismScanAt15104 : segment (window pair) 15104 64 = true := by decide +kernel
theorem PrismScanAt15168 : segment (window pair) 15168 64 = true := by decide +kernel
theorem PrismScanAt15232 : segment (window pair) 15232 64 = true := by decide +kernel
theorem PrismScanAt15296 : segment (window pair) 15296 64 = true := by decide +kernel

theorem PrismScanBlock14 : Covers (window pair) 14336 15360 :=
  (Covers.join (Covers.join (Covers.join (Covers.join (from_segment PrismScanAt14336) (from_segment PrismScanAt14400)) (Covers.join (from_segment PrismScanAt14464) (from_segment PrismScanAt14528))) (Covers.join (Covers.join (from_segment PrismScanAt14592) (from_segment PrismScanAt14656)) (Covers.join (from_segment PrismScanAt14720) (from_segment PrismScanAt14784)))) (Covers.join (Covers.join (Covers.join (from_segment PrismScanAt14848) (from_segment PrismScanAt14912)) (Covers.join (from_segment PrismScanAt14976) (from_segment PrismScanAt15040))) (Covers.join (Covers.join (from_segment PrismScanAt15104) (from_segment PrismScanAt15168)) (Covers.join (from_segment PrismScanAt15232) (from_segment PrismScanAt15296)))))

end Plaquette.Seven.Prism.Data
