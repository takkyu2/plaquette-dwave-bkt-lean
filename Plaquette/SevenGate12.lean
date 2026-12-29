module

public import Plaquette.SevenRoster
public import Plaquette.SevenCover
public import Plaquette.SevenForm

/-! Closed row checks on disjoint intervals. -/
@[expose] public section
namespace Plaquette.Seven.Roster
set_option maxRecDepth 4096
set_option maxHeartbeats 16000000
theorem SevenGateAt12288 : segment check 12288 64 = true := by decide +kernel
theorem SevenGateAt12352 : segment check 12352 64 = true := by decide +kernel
theorem SevenGateAt12416 : segment check 12416 64 = true := by decide +kernel
theorem SevenGateAt12480 : segment check 12480 64 = true := by decide +kernel
theorem SevenGateAt12544 : segment check 12544 64 = true := by decide +kernel
theorem SevenGateAt12608 : segment check 12608 64 = true := by decide +kernel
theorem SevenGateAt12672 : segment check 12672 64 = true := by decide +kernel
theorem SevenGateAt12736 : segment check 12736 64 = true := by decide +kernel
theorem SevenGateAt12800 : segment check 12800 64 = true := by decide +kernel
theorem SevenGateAt12864 : segment check 12864 64 = true := by decide +kernel
theorem SevenGateAt12928 : segment check 12928 64 = true := by decide +kernel
theorem SevenGateAt12992 : segment check 12992 64 = true := by decide +kernel
theorem SevenGateAt13056 : segment check 13056 64 = true := by decide +kernel
theorem SevenGateAt13120 : segment check 13120 64 = true := by decide +kernel
theorem SevenGateAt13184 : segment check 13184 64 = true := by decide +kernel
theorem SevenGateAt13248 : segment check 13248 64 = true := by decide +kernel

theorem SevenGateBlock12 : Covers check 12288 13312 :=
  (Covers.join (Covers.join (Covers.join (Covers.join (from_segment SevenGateAt12288) (from_segment SevenGateAt12352)) (Covers.join (from_segment SevenGateAt12416) (from_segment SevenGateAt12480))) (Covers.join (Covers.join (from_segment SevenGateAt12544) (from_segment SevenGateAt12608)) (Covers.join (from_segment SevenGateAt12672) (from_segment SevenGateAt12736)))) (Covers.join (Covers.join (Covers.join (from_segment SevenGateAt12800) (from_segment SevenGateAt12864)) (Covers.join (from_segment SevenGateAt12928) (from_segment SevenGateAt12992))) (Covers.join (Covers.join (from_segment SevenGateAt13056) (from_segment SevenGateAt13120)) (Covers.join (from_segment SevenGateAt13184) (from_segment SevenGateAt13248)))))

end Plaquette.Seven.Roster
