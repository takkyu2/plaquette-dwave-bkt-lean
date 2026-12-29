module

public import Plaquette.SevenRoster
public import Plaquette.SevenCover
public import Plaquette.SevenForm

/-! Closed row checks on disjoint intervals. -/
@[expose] public section
namespace Plaquette.Seven.Roster
set_option maxRecDepth 4096
set_option maxHeartbeats 16000000
theorem SevenGateAt4096 : segment check 4096 64 = true := by decide +kernel
theorem SevenGateAt4160 : segment check 4160 64 = true := by decide +kernel
theorem SevenGateAt4224 : segment check 4224 64 = true := by decide +kernel
theorem SevenGateAt4288 : segment check 4288 64 = true := by decide +kernel
theorem SevenGateAt4352 : segment check 4352 64 = true := by decide +kernel
theorem SevenGateAt4416 : segment check 4416 64 = true := by decide +kernel
theorem SevenGateAt4480 : segment check 4480 64 = true := by decide +kernel
theorem SevenGateAt4544 : segment check 4544 64 = true := by decide +kernel
theorem SevenGateAt4608 : segment check 4608 64 = true := by decide +kernel
theorem SevenGateAt4672 : segment check 4672 64 = true := by decide +kernel
theorem SevenGateAt4736 : segment check 4736 64 = true := by decide +kernel
theorem SevenGateAt4800 : segment check 4800 64 = true := by decide +kernel
theorem SevenGateAt4864 : segment check 4864 64 = true := by decide +kernel
theorem SevenGateAt4928 : segment check 4928 64 = true := by decide +kernel
theorem SevenGateAt4992 : segment check 4992 64 = true := by decide +kernel
theorem SevenGateAt5056 : segment check 5056 64 = true := by decide +kernel

theorem SevenGateBlock4 : Covers check 4096 5120 :=
  (Covers.join (Covers.join (Covers.join (Covers.join (from_segment SevenGateAt4096) (from_segment SevenGateAt4160)) (Covers.join (from_segment SevenGateAt4224) (from_segment SevenGateAt4288))) (Covers.join (Covers.join (from_segment SevenGateAt4352) (from_segment SevenGateAt4416)) (Covers.join (from_segment SevenGateAt4480) (from_segment SevenGateAt4544)))) (Covers.join (Covers.join (Covers.join (from_segment SevenGateAt4608) (from_segment SevenGateAt4672)) (Covers.join (from_segment SevenGateAt4736) (from_segment SevenGateAt4800))) (Covers.join (Covers.join (from_segment SevenGateAt4864) (from_segment SevenGateAt4928)) (Covers.join (from_segment SevenGateAt4992) (from_segment SevenGateAt5056)))))

end Plaquette.Seven.Roster
