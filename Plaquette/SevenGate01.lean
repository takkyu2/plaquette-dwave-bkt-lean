module

public import Plaquette.SevenRoster
public import Plaquette.SevenCover
public import Plaquette.SevenForm

/-! Closed row checks on disjoint intervals. -/
@[expose] public section
namespace Plaquette.Seven.Roster
set_option maxRecDepth 4096
set_option maxHeartbeats 16000000
theorem SevenGateAt1024 : segment check 1024 64 = true := by decide +kernel
theorem SevenGateAt1088 : segment check 1088 64 = true := by decide +kernel
theorem SevenGateAt1152 : segment check 1152 64 = true := by decide +kernel
theorem SevenGateAt1216 : segment check 1216 64 = true := by decide +kernel
theorem SevenGateAt1280 : segment check 1280 64 = true := by decide +kernel
theorem SevenGateAt1344 : segment check 1344 64 = true := by decide +kernel
theorem SevenGateAt1408 : segment check 1408 64 = true := by decide +kernel
theorem SevenGateAt1472 : segment check 1472 64 = true := by decide +kernel
theorem SevenGateAt1536 : segment check 1536 64 = true := by decide +kernel
theorem SevenGateAt1600 : segment check 1600 64 = true := by decide +kernel
theorem SevenGateAt1664 : segment check 1664 64 = true := by decide +kernel
theorem SevenGateAt1728 : segment check 1728 64 = true := by decide +kernel
theorem SevenGateAt1792 : segment check 1792 64 = true := by decide +kernel
theorem SevenGateAt1856 : segment check 1856 64 = true := by decide +kernel
theorem SevenGateAt1920 : segment check 1920 64 = true := by decide +kernel
theorem SevenGateAt1984 : segment check 1984 64 = true := by decide +kernel

theorem SevenGateBlock1 : Covers check 1024 2048 :=
  (Covers.join (Covers.join (Covers.join (Covers.join (from_segment SevenGateAt1024) (from_segment SevenGateAt1088)) (Covers.join (from_segment SevenGateAt1152) (from_segment SevenGateAt1216))) (Covers.join (Covers.join (from_segment SevenGateAt1280) (from_segment SevenGateAt1344)) (Covers.join (from_segment SevenGateAt1408) (from_segment SevenGateAt1472)))) (Covers.join (Covers.join (Covers.join (from_segment SevenGateAt1536) (from_segment SevenGateAt1600)) (Covers.join (from_segment SevenGateAt1664) (from_segment SevenGateAt1728))) (Covers.join (Covers.join (from_segment SevenGateAt1792) (from_segment SevenGateAt1856)) (Covers.join (from_segment SevenGateAt1920) (from_segment SevenGateAt1984)))))

end Plaquette.Seven.Roster
