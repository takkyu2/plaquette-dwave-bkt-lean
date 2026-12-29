module

public import Plaquette.SevenRoster
public import Plaquette.SevenCover
public import Plaquette.SevenForm

/-! Closed row checks on disjoint intervals. -/
@[expose] public section
namespace Plaquette.Seven.Roster
set_option maxRecDepth 4096
set_option maxHeartbeats 16000000
theorem SevenGateAt10240 : segment check 10240 64 = true := by decide +kernel
theorem SevenGateAt10304 : segment check 10304 64 = true := by decide +kernel
theorem SevenGateAt10368 : segment check 10368 64 = true := by decide +kernel
theorem SevenGateAt10432 : segment check 10432 64 = true := by decide +kernel
theorem SevenGateAt10496 : segment check 10496 64 = true := by decide +kernel
theorem SevenGateAt10560 : segment check 10560 64 = true := by decide +kernel
theorem SevenGateAt10624 : segment check 10624 64 = true := by decide +kernel
theorem SevenGateAt10688 : segment check 10688 64 = true := by decide +kernel
theorem SevenGateAt10752 : segment check 10752 64 = true := by decide +kernel
theorem SevenGateAt10816 : segment check 10816 64 = true := by decide +kernel
theorem SevenGateAt10880 : segment check 10880 64 = true := by decide +kernel
theorem SevenGateAt10944 : segment check 10944 64 = true := by decide +kernel
theorem SevenGateAt11008 : segment check 11008 64 = true := by decide +kernel
theorem SevenGateAt11072 : segment check 11072 64 = true := by decide +kernel
theorem SevenGateAt11136 : segment check 11136 64 = true := by decide +kernel
theorem SevenGateAt11200 : segment check 11200 64 = true := by decide +kernel

theorem SevenGateBlock10 : Covers check 10240 11264 :=
  (Covers.join (Covers.join (Covers.join (Covers.join (from_segment SevenGateAt10240) (from_segment SevenGateAt10304)) (Covers.join (from_segment SevenGateAt10368) (from_segment SevenGateAt10432))) (Covers.join (Covers.join (from_segment SevenGateAt10496) (from_segment SevenGateAt10560)) (Covers.join (from_segment SevenGateAt10624) (from_segment SevenGateAt10688)))) (Covers.join (Covers.join (Covers.join (from_segment SevenGateAt10752) (from_segment SevenGateAt10816)) (Covers.join (from_segment SevenGateAt10880) (from_segment SevenGateAt10944))) (Covers.join (Covers.join (from_segment SevenGateAt11008) (from_segment SevenGateAt11072)) (Covers.join (from_segment SevenGateAt11136) (from_segment SevenGateAt11200)))))

end Plaquette.Seven.Roster
