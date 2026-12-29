module

public import Plaquette.SevenRoster
public import Plaquette.SevenCover
public import Plaquette.SevenForm

/-! Closed row checks on disjoint intervals. -/
@[expose] public section
namespace Plaquette.Seven.Roster
set_option maxRecDepth 4096
set_option maxHeartbeats 16000000
theorem SevenGateAt13312 : segment check 13312 64 = true := by decide +kernel
theorem SevenGateAt13376 : segment check 13376 64 = true := by decide +kernel
theorem SevenGateAt13440 : segment check 13440 64 = true := by decide +kernel
theorem SevenGateAt13504 : segment check 13504 64 = true := by decide +kernel
theorem SevenGateAt13568 : segment check 13568 64 = true := by decide +kernel
theorem SevenGateAt13632 : segment check 13632 64 = true := by decide +kernel
theorem SevenGateAt13696 : segment check 13696 64 = true := by decide +kernel
theorem SevenGateAt13760 : segment check 13760 64 = true := by decide +kernel
theorem SevenGateAt13824 : segment check 13824 64 = true := by decide +kernel
theorem SevenGateAt13888 : segment check 13888 64 = true := by decide +kernel
theorem SevenGateAt13952 : segment check 13952 64 = true := by decide +kernel
theorem SevenGateAt14016 : segment check 14016 64 = true := by decide +kernel
theorem SevenGateAt14080 : segment check 14080 64 = true := by decide +kernel
theorem SevenGateAt14144 : segment check 14144 64 = true := by decide +kernel
theorem SevenGateAt14208 : segment check 14208 64 = true := by decide +kernel
theorem SevenGateAt14272 : segment check 14272 64 = true := by decide +kernel

theorem SevenGateBlock13 : Covers check 13312 14336 :=
  (Covers.join (Covers.join (Covers.join (Covers.join (from_segment SevenGateAt13312) (from_segment SevenGateAt13376)) (Covers.join (from_segment SevenGateAt13440) (from_segment SevenGateAt13504))) (Covers.join (Covers.join (from_segment SevenGateAt13568) (from_segment SevenGateAt13632)) (Covers.join (from_segment SevenGateAt13696) (from_segment SevenGateAt13760)))) (Covers.join (Covers.join (Covers.join (from_segment SevenGateAt13824) (from_segment SevenGateAt13888)) (Covers.join (from_segment SevenGateAt13952) (from_segment SevenGateAt14016))) (Covers.join (Covers.join (from_segment SevenGateAt14080) (from_segment SevenGateAt14144)) (Covers.join (from_segment SevenGateAt14208) (from_segment SevenGateAt14272)))))

end Plaquette.Seven.Roster
