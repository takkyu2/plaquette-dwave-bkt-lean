module

public import Plaquette.SevenRoster
public import Plaquette.SevenCover
public import Plaquette.SevenForm

/-! Closed row checks on disjoint intervals. -/
@[expose] public section
namespace Plaquette.Seven.Roster
set_option maxRecDepth 4096
set_option maxHeartbeats 16000000
theorem SevenGateAt9216 : segment check 9216 64 = true := by decide +kernel
theorem SevenGateAt9280 : segment check 9280 64 = true := by decide +kernel
theorem SevenGateAt9344 : segment check 9344 64 = true := by decide +kernel
theorem SevenGateAt9408 : segment check 9408 64 = true := by decide +kernel
theorem SevenGateAt9472 : segment check 9472 64 = true := by decide +kernel
theorem SevenGateAt9536 : segment check 9536 64 = true := by decide +kernel
theorem SevenGateAt9600 : segment check 9600 64 = true := by decide +kernel
theorem SevenGateAt9664 : segment check 9664 64 = true := by decide +kernel
theorem SevenGateAt9728 : segment check 9728 64 = true := by decide +kernel
theorem SevenGateAt9792 : segment check 9792 64 = true := by decide +kernel
theorem SevenGateAt9856 : segment check 9856 64 = true := by decide +kernel
theorem SevenGateAt9920 : segment check 9920 64 = true := by decide +kernel
theorem SevenGateAt9984 : segment check 9984 64 = true := by decide +kernel
theorem SevenGateAt10048 : segment check 10048 64 = true := by decide +kernel
theorem SevenGateAt10112 : segment check 10112 64 = true := by decide +kernel
theorem SevenGateAt10176 : segment check 10176 64 = true := by decide +kernel

theorem SevenGateBlock9 : Covers check 9216 10240 :=
  (Covers.join (Covers.join (Covers.join (Covers.join (from_segment SevenGateAt9216) (from_segment SevenGateAt9280)) (Covers.join (from_segment SevenGateAt9344) (from_segment SevenGateAt9408))) (Covers.join (Covers.join (from_segment SevenGateAt9472) (from_segment SevenGateAt9536)) (Covers.join (from_segment SevenGateAt9600) (from_segment SevenGateAt9664)))) (Covers.join (Covers.join (Covers.join (from_segment SevenGateAt9728) (from_segment SevenGateAt9792)) (Covers.join (from_segment SevenGateAt9856) (from_segment SevenGateAt9920))) (Covers.join (Covers.join (from_segment SevenGateAt9984) (from_segment SevenGateAt10048)) (Covers.join (from_segment SevenGateAt10112) (from_segment SevenGateAt10176)))))

end Plaquette.Seven.Roster
