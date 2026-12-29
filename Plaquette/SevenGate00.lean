module

public import Plaquette.SevenRoster
public import Plaquette.SevenCover
public import Plaquette.SevenForm

/-! Closed row checks on disjoint intervals. -/
@[expose] public section
namespace Plaquette.Seven.Roster
set_option maxRecDepth 4096
set_option maxHeartbeats 16000000
theorem SevenGateAt0 : segment check 0 64 = true := by decide +kernel
theorem SevenGateAt64 : segment check 64 64 = true := by decide +kernel
theorem SevenGateAt128 : segment check 128 64 = true := by decide +kernel
theorem SevenGateAt192 : segment check 192 64 = true := by decide +kernel
theorem SevenGateAt256 : segment check 256 64 = true := by decide +kernel
theorem SevenGateAt320 : segment check 320 64 = true := by decide +kernel
theorem SevenGateAt384 : segment check 384 64 = true := by decide +kernel
theorem SevenGateAt448 : segment check 448 64 = true := by decide +kernel
theorem SevenGateAt512 : segment check 512 64 = true := by decide +kernel
theorem SevenGateAt576 : segment check 576 64 = true := by decide +kernel
theorem SevenGateAt640 : segment check 640 64 = true := by decide +kernel
theorem SevenGateAt704 : segment check 704 64 = true := by decide +kernel
theorem SevenGateAt768 : segment check 768 64 = true := by decide +kernel
theorem SevenGateAt832 : segment check 832 64 = true := by decide +kernel
theorem SevenGateAt896 : segment check 896 64 = true := by decide +kernel
theorem SevenGateAt960 : segment check 960 64 = true := by decide +kernel

theorem SevenGateBlock0 : Covers check 0 1024 :=
  (Covers.join (Covers.join (Covers.join (Covers.join (from_segment SevenGateAt0) (from_segment SevenGateAt64)) (Covers.join (from_segment SevenGateAt128) (from_segment SevenGateAt192))) (Covers.join (Covers.join (from_segment SevenGateAt256) (from_segment SevenGateAt320)) (Covers.join (from_segment SevenGateAt384) (from_segment SevenGateAt448)))) (Covers.join (Covers.join (Covers.join (from_segment SevenGateAt512) (from_segment SevenGateAt576)) (Covers.join (from_segment SevenGateAt640) (from_segment SevenGateAt704))) (Covers.join (Covers.join (from_segment SevenGateAt768) (from_segment SevenGateAt832)) (Covers.join (from_segment SevenGateAt896) (from_segment SevenGateAt960)))))

end Plaquette.Seven.Roster
