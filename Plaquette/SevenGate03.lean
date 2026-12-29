module

public import Plaquette.SevenRoster
public import Plaquette.SevenCover
public import Plaquette.SevenForm

/-! Closed row checks on disjoint intervals. -/
@[expose] public section
namespace Plaquette.Seven.Roster
set_option maxRecDepth 4096
set_option maxHeartbeats 16000000
theorem SevenGateAt3072 : segment check 3072 64 = true := by decide +kernel
theorem SevenGateAt3136 : segment check 3136 64 = true := by decide +kernel
theorem SevenGateAt3200 : segment check 3200 64 = true := by decide +kernel
theorem SevenGateAt3264 : segment check 3264 64 = true := by decide +kernel
theorem SevenGateAt3328 : segment check 3328 64 = true := by decide +kernel
theorem SevenGateAt3392 : segment check 3392 64 = true := by decide +kernel
theorem SevenGateAt3456 : segment check 3456 64 = true := by decide +kernel
theorem SevenGateAt3520 : segment check 3520 64 = true := by decide +kernel
theorem SevenGateAt3584 : segment check 3584 64 = true := by decide +kernel
theorem SevenGateAt3648 : segment check 3648 64 = true := by decide +kernel
theorem SevenGateAt3712 : segment check 3712 64 = true := by decide +kernel
theorem SevenGateAt3776 : segment check 3776 64 = true := by decide +kernel
theorem SevenGateAt3840 : segment check 3840 64 = true := by decide +kernel
theorem SevenGateAt3904 : segment check 3904 64 = true := by decide +kernel
theorem SevenGateAt3968 : segment check 3968 64 = true := by decide +kernel
theorem SevenGateAt4032 : segment check 4032 64 = true := by decide +kernel

theorem SevenGateBlock3 : Covers check 3072 4096 :=
  (Covers.join (Covers.join (Covers.join (Covers.join (from_segment SevenGateAt3072) (from_segment SevenGateAt3136)) (Covers.join (from_segment SevenGateAt3200) (from_segment SevenGateAt3264))) (Covers.join (Covers.join (from_segment SevenGateAt3328) (from_segment SevenGateAt3392)) (Covers.join (from_segment SevenGateAt3456) (from_segment SevenGateAt3520)))) (Covers.join (Covers.join (Covers.join (from_segment SevenGateAt3584) (from_segment SevenGateAt3648)) (Covers.join (from_segment SevenGateAt3712) (from_segment SevenGateAt3776))) (Covers.join (Covers.join (from_segment SevenGateAt3840) (from_segment SevenGateAt3904)) (Covers.join (from_segment SevenGateAt3968) (from_segment SevenGateAt4032)))))

end Plaquette.Seven.Roster
