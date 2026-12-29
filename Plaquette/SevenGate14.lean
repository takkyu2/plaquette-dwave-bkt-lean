module

public import Plaquette.SevenRoster
public import Plaquette.SevenCover
public import Plaquette.SevenForm

/-! Closed row checks on disjoint intervals. -/
@[expose] public section
namespace Plaquette.Seven.Roster
set_option maxRecDepth 4096
set_option maxHeartbeats 16000000
theorem SevenGateAt14336 : segment check 14336 64 = true := by decide +kernel
theorem SevenGateAt14400 : segment check 14400 64 = true := by decide +kernel
theorem SevenGateAt14464 : segment check 14464 64 = true := by decide +kernel
theorem SevenGateAt14528 : segment check 14528 64 = true := by decide +kernel
theorem SevenGateAt14592 : segment check 14592 64 = true := by decide +kernel
theorem SevenGateAt14656 : segment check 14656 64 = true := by decide +kernel
theorem SevenGateAt14720 : segment check 14720 64 = true := by decide +kernel
theorem SevenGateAt14784 : segment check 14784 64 = true := by decide +kernel
theorem SevenGateAt14848 : segment check 14848 64 = true := by decide +kernel
theorem SevenGateAt14912 : segment check 14912 64 = true := by decide +kernel
theorem SevenGateAt14976 : segment check 14976 64 = true := by decide +kernel
theorem SevenGateAt15040 : segment check 15040 64 = true := by decide +kernel
theorem SevenGateAt15104 : segment check 15104 64 = true := by decide +kernel
theorem SevenGateAt15168 : segment check 15168 64 = true := by decide +kernel
theorem SevenGateAt15232 : segment check 15232 64 = true := by decide +kernel
theorem SevenGateAt15296 : segment check 15296 64 = true := by decide +kernel

theorem SevenGateBlock14 : Covers check 14336 15360 :=
  (Covers.join (Covers.join (Covers.join (Covers.join (from_segment SevenGateAt14336) (from_segment SevenGateAt14400)) (Covers.join (from_segment SevenGateAt14464) (from_segment SevenGateAt14528))) (Covers.join (Covers.join (from_segment SevenGateAt14592) (from_segment SevenGateAt14656)) (Covers.join (from_segment SevenGateAt14720) (from_segment SevenGateAt14784)))) (Covers.join (Covers.join (Covers.join (from_segment SevenGateAt14848) (from_segment SevenGateAt14912)) (Covers.join (from_segment SevenGateAt14976) (from_segment SevenGateAt15040))) (Covers.join (Covers.join (from_segment SevenGateAt15104) (from_segment SevenGateAt15168)) (Covers.join (from_segment SevenGateAt15232) (from_segment SevenGateAt15296)))))

end Plaquette.Seven.Roster
