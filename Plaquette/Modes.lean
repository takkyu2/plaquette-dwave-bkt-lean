module

public import Plaquette.Orbit
import Mathlib.Tactic.NormNum

/-! The constant orbital fed by the two-electron state and the staggered
orbital fed by the four-electron state have energy at least 2.1. -/

@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Local
open Sparse Tensor

set_option maxRecDepth 5000
set_option maxHeartbeats 1000000

def r0 : Fin 3 → Fin 3 → ℤ := ![![0,-2,-1],![-3,1,2],![3,1,-1]]
def r1 : Fin 3 → Fin 3 → ℤ := ![![0,2,1],![-3,-1,-2],![3,-1,1]]
def r2 : Fin 3 → Fin 2 → ℤ := ![![-3,0],![3,-3],![0,3]]

theorem r0_ok : represents false false k0 sc f53 r0 = true := by decide +kernel
theorem r1_ok : represents false true k0 sc f27 r1 = true := by decide +kernel
theorem r2_ok : represents true false kπ bc f29 r2 = true := by decide +kernel
theorem r3_ok : represents true true kπ bc f55 r2 = true := by decide +kernel
theorem fast53 : f53.fast = true := by decide +kernel
theorem fast27 : f27.fast = true := by decide +kernel
theorem fast29 : f29.fast = true := by decide +kernel
theorem fast55 : f55.fast = true := by decide +kernel

variable {l : Levels} {U d e : ℝ} {x : Vec}
theorem Matches.k0 (h : Matches l U d) (he : base l U d *ᵥ x = e • x) (hp : e < peak)
    (s : Bool) : component k0 (S l x s) = 0 := by
  rw [S,sUnit,emit_scale,sVec]
  cases s
  · rw [represented_zero r0_ok fast53 h he hp,mul_zero]
  · rw [represented_zero r1_ok fast27 h he hp,mul_zero]

theorem Matches.kπ (h : Matches l U d) (he : base l U d *ᵥ x = e • x) (hp : e < peak)
    (s : Bool) : component kπ (B l x s) = 0 := by
  rw [B,bUnit,emit_scale,bVec]
  cases s
  · rw [represented_zero r2_ok fast29 h he hp,mul_zero]
  · rw [represented_zero r3_ok fast55 h he hp,mul_zero]

end Local
end Plaquette
