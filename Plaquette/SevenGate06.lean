module

public import Plaquette.SevenRoster
public import Plaquette.SevenCover
public import Plaquette.SevenForm

/-! Closed row checks on disjoint intervals. -/
@[expose] public section
namespace Plaquette.Seven.Roster
set_option maxRecDepth 4096
set_option maxHeartbeats 16000000
theorem SevenGateAt6144 : segment check 6144 64 = true := by decide +kernel
theorem SevenGateAt6208 : segment check 6208 64 = true := by decide +kernel
theorem SevenGateAt6272 : segment check 6272 64 = true := by decide +kernel
theorem SevenGateAt6336 : segment check 6336 64 = true := by decide +kernel
theorem SevenGateAt6400 : segment check 6400 64 = true := by decide +kernel
theorem SevenGateAt6464 : segment check 6464 64 = true := by decide +kernel
theorem SevenGateAt6528 : segment check 6528 64 = true := by decide +kernel
theorem SevenGateAt6592 : segment check 6592 64 = true := by decide +kernel
theorem SevenGateAt6656 : segment check 6656 64 = true := by decide +kernel
theorem SevenGateAt6720 : segment check 6720 64 = true := by decide +kernel
theorem SevenGateAt6784 : segment check 6784 64 = true := by decide +kernel
theorem SevenGateAt6848 : segment check 6848 64 = true := by decide +kernel
theorem SevenGateAt6912 : segment check 6912 64 = true := by decide +kernel
theorem SevenGateAt6976 : segment check 6976 64 = true := by decide +kernel
theorem SevenGateAt7040 : segment check 7040 64 = true := by decide +kernel
theorem SevenGateAt7104 : segment check 7104 64 = true := by decide +kernel

theorem SevenGateBlock6 : Covers check 6144 7168 :=
  (Covers.join (Covers.join (Covers.join (Covers.join (from_segment SevenGateAt6144) (from_segment SevenGateAt6208)) (Covers.join (from_segment SevenGateAt6272) (from_segment SevenGateAt6336))) (Covers.join (Covers.join (from_segment SevenGateAt6400) (from_segment SevenGateAt6464)) (Covers.join (from_segment SevenGateAt6528) (from_segment SevenGateAt6592)))) (Covers.join (Covers.join (Covers.join (from_segment SevenGateAt6656) (from_segment SevenGateAt6720)) (Covers.join (from_segment SevenGateAt6784) (from_segment SevenGateAt6848))) (Covers.join (Covers.join (from_segment SevenGateAt6912) (from_segment SevenGateAt6976)) (Covers.join (from_segment SevenGateAt7040) (from_segment SevenGateAt7104)))))

end Plaquette.Seven.Roster
