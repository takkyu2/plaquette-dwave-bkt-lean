module

public import Plaquette.SevenRoster
public import Plaquette.SevenCover
public import Plaquette.SevenForm

/-! Closed row checks on disjoint intervals. -/
@[expose] public section
namespace Plaquette.Seven.Roster
set_option maxRecDepth 4096
set_option maxHeartbeats 16000000
theorem SevenGateAt8192 : segment check 8192 64 = true := by decide +kernel
theorem SevenGateAt8256 : segment check 8256 64 = true := by decide +kernel
theorem SevenGateAt8320 : segment check 8320 64 = true := by decide +kernel
theorem SevenGateAt8384 : segment check 8384 64 = true := by decide +kernel
theorem SevenGateAt8448 : segment check 8448 64 = true := by decide +kernel
theorem SevenGateAt8512 : segment check 8512 64 = true := by decide +kernel
theorem SevenGateAt8576 : segment check 8576 64 = true := by decide +kernel
theorem SevenGateAt8640 : segment check 8640 64 = true := by decide +kernel
theorem SevenGateAt8704 : segment check 8704 64 = true := by decide +kernel
theorem SevenGateAt8768 : segment check 8768 64 = true := by decide +kernel
theorem SevenGateAt8832 : segment check 8832 64 = true := by decide +kernel
theorem SevenGateAt8896 : segment check 8896 64 = true := by decide +kernel
theorem SevenGateAt8960 : segment check 8960 64 = true := by decide +kernel
theorem SevenGateAt9024 : segment check 9024 64 = true := by decide +kernel
theorem SevenGateAt9088 : segment check 9088 64 = true := by decide +kernel
theorem SevenGateAt9152 : segment check 9152 64 = true := by decide +kernel

theorem SevenGateBlock8 : Covers check 8192 9216 :=
  (Covers.join (Covers.join (Covers.join (Covers.join (from_segment SevenGateAt8192) (from_segment SevenGateAt8256)) (Covers.join (from_segment SevenGateAt8320) (from_segment SevenGateAt8384))) (Covers.join (Covers.join (from_segment SevenGateAt8448) (from_segment SevenGateAt8512)) (Covers.join (from_segment SevenGateAt8576) (from_segment SevenGateAt8640)))) (Covers.join (Covers.join (Covers.join (from_segment SevenGateAt8704) (from_segment SevenGateAt8768)) (Covers.join (from_segment SevenGateAt8832) (from_segment SevenGateAt8896))) (Covers.join (Covers.join (from_segment SevenGateAt8960) (from_segment SevenGateAt9024)) (Covers.join (from_segment SevenGateAt9088) (from_segment SevenGateAt9152)))))

end Plaquette.Seven.Roster
