module

public import Plaquette.SevenRoster
public import Plaquette.SevenCover
public import Plaquette.SevenForm

/-! Closed row checks on disjoint intervals. -/
@[expose] public section
namespace Plaquette.Seven.Roster
set_option maxRecDepth 4096
set_option maxHeartbeats 16000000
theorem SevenGateAt15360 : segment check 15360 64 = true := by decide +kernel
theorem SevenGateAt15424 : segment check 15424 64 = true := by decide +kernel
theorem SevenGateAt15488 : segment check 15488 64 = true := by decide +kernel
theorem SevenGateAt15552 : segment check 15552 64 = true := by decide +kernel
theorem SevenGateAt15616 : segment check 15616 64 = true := by decide +kernel
theorem SevenGateAt15680 : segment check 15680 64 = true := by decide +kernel
theorem SevenGateAt15744 : segment check 15744 64 = true := by decide +kernel
theorem SevenGateAt15808 : segment check 15808 64 = true := by decide +kernel
theorem SevenGateAt15872 : segment check 15872 64 = true := by decide +kernel
theorem SevenGateAt15936 : segment check 15936 64 = true := by decide +kernel
theorem SevenGateAt16000 : segment check 16000 64 = true := by decide +kernel
theorem SevenGateAt16064 : segment check 16064 64 = true := by decide +kernel
theorem SevenGateAt16128 : segment check 16128 64 = true := by decide +kernel
theorem SevenGateAt16192 : segment check 16192 64 = true := by decide +kernel
theorem SevenGateAt16256 : segment check 16256 64 = true := by decide +kernel
theorem SevenGateAt16320 : segment check 16320 64 = true := by decide +kernel

theorem SevenGateBlock15 : Covers check 15360 16384 :=
  (Covers.join (Covers.join (Covers.join (Covers.join (from_segment SevenGateAt15360) (from_segment SevenGateAt15424)) (Covers.join (from_segment SevenGateAt15488) (from_segment SevenGateAt15552))) (Covers.join (Covers.join (from_segment SevenGateAt15616) (from_segment SevenGateAt15680)) (Covers.join (from_segment SevenGateAt15744) (from_segment SevenGateAt15808)))) (Covers.join (Covers.join (Covers.join (from_segment SevenGateAt15872) (from_segment SevenGateAt15936)) (Covers.join (from_segment SevenGateAt16000) (from_segment SevenGateAt16064))) (Covers.join (Covers.join (from_segment SevenGateAt16128) (from_segment SevenGateAt16192)) (Covers.join (from_segment SevenGateAt16256) (from_segment SevenGateAt16320)))))

end Plaquette.Seven.Roster
