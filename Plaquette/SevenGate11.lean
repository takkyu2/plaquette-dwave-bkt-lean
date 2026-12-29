module

public import Plaquette.SevenRoster
public import Plaquette.SevenCover
public import Plaquette.SevenForm

/-! Closed row checks on disjoint intervals. -/
@[expose] public section
namespace Plaquette.Seven.Roster
set_option maxRecDepth 4096
set_option maxHeartbeats 16000000
theorem SevenGateAt11264 : segment check 11264 64 = true := by decide +kernel
theorem SevenGateAt11328 : segment check 11328 64 = true := by decide +kernel
theorem SevenGateAt11392 : segment check 11392 64 = true := by decide +kernel
theorem SevenGateAt11456 : segment check 11456 64 = true := by decide +kernel
theorem SevenGateAt11520 : segment check 11520 64 = true := by decide +kernel
theorem SevenGateAt11584 : segment check 11584 64 = true := by decide +kernel
theorem SevenGateAt11648 : segment check 11648 64 = true := by decide +kernel
theorem SevenGateAt11712 : segment check 11712 64 = true := by decide +kernel
theorem SevenGateAt11776 : segment check 11776 64 = true := by decide +kernel
theorem SevenGateAt11840 : segment check 11840 64 = true := by decide +kernel
theorem SevenGateAt11904 : segment check 11904 64 = true := by decide +kernel
theorem SevenGateAt11968 : segment check 11968 64 = true := by decide +kernel
theorem SevenGateAt12032 : segment check 12032 64 = true := by decide +kernel
theorem SevenGateAt12096 : segment check 12096 64 = true := by decide +kernel
theorem SevenGateAt12160 : segment check 12160 64 = true := by decide +kernel
theorem SevenGateAt12224 : segment check 12224 64 = true := by decide +kernel

theorem SevenGateBlock11 : Covers check 11264 12288 :=
  (Covers.join (Covers.join (Covers.join (Covers.join (from_segment SevenGateAt11264) (from_segment SevenGateAt11328)) (Covers.join (from_segment SevenGateAt11392) (from_segment SevenGateAt11456))) (Covers.join (Covers.join (from_segment SevenGateAt11520) (from_segment SevenGateAt11584)) (Covers.join (from_segment SevenGateAt11648) (from_segment SevenGateAt11712)))) (Covers.join (Covers.join (Covers.join (from_segment SevenGateAt11776) (from_segment SevenGateAt11840)) (Covers.join (from_segment SevenGateAt11904) (from_segment SevenGateAt11968))) (Covers.join (Covers.join (from_segment SevenGateAt12032) (from_segment SevenGateAt12096)) (Covers.join (from_segment SevenGateAt12160) (from_segment SevenGateAt12224)))))

end Plaquette.Seven.Roster
