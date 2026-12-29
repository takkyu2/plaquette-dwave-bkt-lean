module

public import Plaquette.SevenRoster
public import Plaquette.SevenCover
public import Plaquette.SevenForm

/-! Closed row checks on disjoint intervals. -/
@[expose] public section
namespace Plaquette.Seven.Roster
set_option maxRecDepth 4096
set_option maxHeartbeats 16000000
theorem SevenGateAt5120 : segment check 5120 64 = true := by decide +kernel
theorem SevenGateAt5184 : segment check 5184 64 = true := by decide +kernel
theorem SevenGateAt5248 : segment check 5248 64 = true := by decide +kernel
theorem SevenGateAt5312 : segment check 5312 64 = true := by decide +kernel
theorem SevenGateAt5376 : segment check 5376 64 = true := by decide +kernel
theorem SevenGateAt5440 : segment check 5440 64 = true := by decide +kernel
theorem SevenGateAt5504 : segment check 5504 64 = true := by decide +kernel
theorem SevenGateAt5568 : segment check 5568 64 = true := by decide +kernel
theorem SevenGateAt5632 : segment check 5632 64 = true := by decide +kernel
theorem SevenGateAt5696 : segment check 5696 64 = true := by decide +kernel
theorem SevenGateAt5760 : segment check 5760 64 = true := by decide +kernel
theorem SevenGateAt5824 : segment check 5824 64 = true := by decide +kernel
theorem SevenGateAt5888 : segment check 5888 64 = true := by decide +kernel
theorem SevenGateAt5952 : segment check 5952 64 = true := by decide +kernel
theorem SevenGateAt6016 : segment check 6016 64 = true := by decide +kernel
theorem SevenGateAt6080 : segment check 6080 64 = true := by decide +kernel

theorem SevenGateBlock5 : Covers check 5120 6144 :=
  (Covers.join (Covers.join (Covers.join (Covers.join (from_segment SevenGateAt5120) (from_segment SevenGateAt5184)) (Covers.join (from_segment SevenGateAt5248) (from_segment SevenGateAt5312))) (Covers.join (Covers.join (from_segment SevenGateAt5376) (from_segment SevenGateAt5440)) (Covers.join (from_segment SevenGateAt5504) (from_segment SevenGateAt5568)))) (Covers.join (Covers.join (Covers.join (from_segment SevenGateAt5632) (from_segment SevenGateAt5696)) (Covers.join (from_segment SevenGateAt5760) (from_segment SevenGateAt5824))) (Covers.join (Covers.join (from_segment SevenGateAt5888) (from_segment SevenGateAt5952)) (Covers.join (from_segment SevenGateAt6016) (from_segment SevenGateAt6080)))))

end Plaquette.Seven.Roster
