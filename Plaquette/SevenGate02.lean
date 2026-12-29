module

public import Plaquette.SevenRoster
public import Plaquette.SevenCover
public import Plaquette.SevenForm

/-! Closed row checks on disjoint intervals. -/
@[expose] public section
namespace Plaquette.Seven.Roster
set_option maxRecDepth 4096
set_option maxHeartbeats 16000000
theorem SevenGateAt2048 : segment check 2048 64 = true := by decide +kernel
theorem SevenGateAt2112 : segment check 2112 64 = true := by decide +kernel
theorem SevenGateAt2176 : segment check 2176 64 = true := by decide +kernel
theorem SevenGateAt2240 : segment check 2240 64 = true := by decide +kernel
theorem SevenGateAt2304 : segment check 2304 64 = true := by decide +kernel
theorem SevenGateAt2368 : segment check 2368 64 = true := by decide +kernel
theorem SevenGateAt2432 : segment check 2432 64 = true := by decide +kernel
theorem SevenGateAt2496 : segment check 2496 64 = true := by decide +kernel
theorem SevenGateAt2560 : segment check 2560 64 = true := by decide +kernel
theorem SevenGateAt2624 : segment check 2624 64 = true := by decide +kernel
theorem SevenGateAt2688 : segment check 2688 64 = true := by decide +kernel
theorem SevenGateAt2752 : segment check 2752 64 = true := by decide +kernel
theorem SevenGateAt2816 : segment check 2816 64 = true := by decide +kernel
theorem SevenGateAt2880 : segment check 2880 64 = true := by decide +kernel
theorem SevenGateAt2944 : segment check 2944 64 = true := by decide +kernel
theorem SevenGateAt3008 : segment check 3008 64 = true := by decide +kernel

theorem SevenGateBlock2 : Covers check 2048 3072 :=
  (Covers.join (Covers.join (Covers.join (Covers.join (from_segment SevenGateAt2048) (from_segment SevenGateAt2112)) (Covers.join (from_segment SevenGateAt2176) (from_segment SevenGateAt2240))) (Covers.join (Covers.join (from_segment SevenGateAt2304) (from_segment SevenGateAt2368)) (Covers.join (from_segment SevenGateAt2432) (from_segment SevenGateAt2496)))) (Covers.join (Covers.join (Covers.join (from_segment SevenGateAt2560) (from_segment SevenGateAt2624)) (Covers.join (from_segment SevenGateAt2688) (from_segment SevenGateAt2752))) (Covers.join (Covers.join (from_segment SevenGateAt2816) (from_segment SevenGateAt2880)) (Covers.join (from_segment SevenGateAt2944) (from_segment SevenGateAt3008)))))

end Plaquette.Seven.Roster
