module

public import Plaquette.SevenRoster
public import Plaquette.SevenCover
public import Plaquette.SevenForm

/-! Closed row checks on disjoint intervals. -/
@[expose] public section
namespace Plaquette.Seven.Roster
set_option maxRecDepth 4096
set_option maxHeartbeats 16000000
theorem SevenGateAt7168 : segment check 7168 64 = true := by decide +kernel
theorem SevenGateAt7232 : segment check 7232 64 = true := by decide +kernel
theorem SevenGateAt7296 : segment check 7296 64 = true := by decide +kernel
theorem SevenGateAt7360 : segment check 7360 64 = true := by decide +kernel
theorem SevenGateAt7424 : segment check 7424 64 = true := by decide +kernel
theorem SevenGateAt7488 : segment check 7488 64 = true := by decide +kernel
theorem SevenGateAt7552 : segment check 7552 64 = true := by decide +kernel
theorem SevenGateAt7616 : segment check 7616 64 = true := by decide +kernel
theorem SevenGateAt7680 : segment check 7680 64 = true := by decide +kernel
theorem SevenGateAt7744 : segment check 7744 64 = true := by decide +kernel
theorem SevenGateAt7808 : segment check 7808 64 = true := by decide +kernel
theorem SevenGateAt7872 : segment check 7872 64 = true := by decide +kernel
theorem SevenGateAt7936 : segment check 7936 64 = true := by decide +kernel
theorem SevenGateAt8000 : segment check 8000 64 = true := by decide +kernel
theorem SevenGateAt8064 : segment check 8064 64 = true := by decide +kernel
theorem SevenGateAt8128 : segment check 8128 64 = true := by decide +kernel

theorem SevenGateBlock7 : Covers check 7168 8192 :=
  (Covers.join (Covers.join (Covers.join (Covers.join (from_segment SevenGateAt7168) (from_segment SevenGateAt7232)) (Covers.join (from_segment SevenGateAt7296) (from_segment SevenGateAt7360))) (Covers.join (Covers.join (from_segment SevenGateAt7424) (from_segment SevenGateAt7488)) (Covers.join (from_segment SevenGateAt7552) (from_segment SevenGateAt7616)))) (Covers.join (Covers.join (Covers.join (from_segment SevenGateAt7680) (from_segment SevenGateAt7744)) (Covers.join (from_segment SevenGateAt7808) (from_segment SevenGateAt7872))) (Covers.join (Covers.join (from_segment SevenGateAt7936) (from_segment SevenGateAt8000)) (Covers.join (from_segment SevenGateAt8064) (from_segment SevenGateAt8128)))))

end Plaquette.Seven.Roster
