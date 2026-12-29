module

public import Plaquette.Tiles

/-! Integer certificates for all 138 remaining invariant subspaces. -/

@[expose] public section
namespace Plaquette
namespace Local

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

theorem checkA : groupA.all (fun f => f.b.passes) = true := by decide +kernel
theorem checkB : groupB.all (fun f => f.b.passes) = true := by decide +kernel
theorem checkC : groupC.all (fun f => f.b.passes) = true := by decide +kernel

theorem excited_checks : highFrames.all (fun f => f.b.passes) = true := by
  rw [highFrames,List.all_append,List.all_append,checkA,checkB,checkC]
  rfl

theorem excited_bounds {l : Levels} {U d : ℝ} (h : Matches l U d) :
    ∀ f ∈ highFrames, f.b.good U d l.X l.Y (floorGap f.b.ne/1000) :=
  fun f hf => f.b.sound (List.all_eq_true.mp excited_checks f hf) h

theorem excited_gap {l : Levels} {U d : ℝ} (h : Matches l U d) :
    ∀ f ∈ highFrames, f.b.good U d l.X l.Y (11/1000) :=
  fun f hf => f.b.gap (List.all_eq_true.mp excited_checks f hf) h

end Local
end Plaquette
