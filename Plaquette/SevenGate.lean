module

public import Plaquette.SevenGate00
public import Plaquette.SevenGate01
public import Plaquette.SevenGate02
public import Plaquette.SevenGate03
public import Plaquette.SevenGate04
public import Plaquette.SevenGate05
public import Plaquette.SevenGate06
public import Plaquette.SevenGate07
public import Plaquette.SevenGate08
public import Plaquette.SevenGate09
public import Plaquette.SevenGate10
public import Plaquette.SevenGate11
public import Plaquette.SevenGate12
public import Plaquette.SevenGate13
public import Plaquette.SevenGate14
public import Plaquette.SevenGate15

/-! Closed row checks on disjoint intervals. -/
@[expose] public section
namespace Plaquette.Seven.Roster
set_option maxRecDepth 4096
set_option maxHeartbeats 16000000

theorem SevenGateComplete : Covers check 0 16384 :=
  (Covers.join (Covers.join (Covers.join (Covers.join SevenGateBlock0 SevenGateBlock1) (Covers.join SevenGateBlock2 SevenGateBlock3)) (Covers.join (Covers.join SevenGateBlock4 SevenGateBlock5) (Covers.join SevenGateBlock6 SevenGateBlock7))) (Covers.join (Covers.join (Covers.join SevenGateBlock8 SevenGateBlock9) (Covers.join SevenGateBlock10 SevenGateBlock11)) (Covers.join (Covers.join SevenGateBlock12 SevenGateBlock13) (Covers.join SevenGateBlock14 SevenGateBlock15))))

open Matrix

theorem barrier_bound (x : Vec) (a : readV x first = 0) (b : readV x second = 0) :
    -(12477/1000) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (h 2 (517/1000) 0 1 0 *ᵥ x) :=
  bound_of_audit roster (covered SevenGateComplete) x a b

end Plaquette.Seven.Roster
