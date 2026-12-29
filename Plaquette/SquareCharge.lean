module

public import Plaquette.SquareCut
public import Plaquette.TideRescale
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Near and far seam charges of each individual square insertion. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Surface
open Matrix Tensor Mirror Filter Topology NormedSpace
open scoped Kronecker Matrix.Norms.Operator
namespace SquareBlock
open Crystal Local Plaquette.Lattice
set_option synthInstance.maxSize 4096
variable {n d M m R N : ℕ} {g β : ℝ} {X ι : Type} [Fintype X] [DecidableEq X]
    [Fintype ι] [DecidableEq ι]

open Crystal.Layer Crystal.Canopy Phase
variable (hd : 0 < d) (hn : M + 2*n ≤ 70)

omit [Fintype X] [DecidableEq X] in
theorem near (σ : X → Fin M → Orb → ι) (g : ℝ) (k : ℕ) (i : Entry X M N) :
    Shift (countNear ι N k) (pairOp (reel N) k (wire σ g i))
      (if i.1.1 then 0 else unitCharge i.2) := by
  have he : (if i.1.1 then 0 else unitCharge i.2) =
      -(if i.1.1 then 0 else electron i.2.2.2.1) + -(if i.1.1 then 0 else electron i.2.2.2.1) := by
    unfold unitCharge
    cases i.1.1 <;> cases i.2.2.2.1 <;> norm_num [Local.polarity,electron]
  rw [he]
  apply Phase.pair_shift
  intro b u c hc
  obtain ⟨h₁,h₂⟩ := wire_support σ g i b u c hc
  rw [Phase.seam,h₁,Phase.transfer,h₂]

variable (he : Even d) (hg : 0 < g) (ht : 80*N ≤ β)

def dial (a : Fin n) (b : Cycle d) : Rose.Dial (cut hd hn he hg ht a b) :=
  fun k => countNear (Crystal.Slice a d × Tile M) N k

theorem charge (a : Fin n) (b : Cycle d) (R m : ℕ) (hl : 80*(R*m:ℕ) ≤ β) :
    Rose.Charge (cut hd hn he hg hl a b) (fun s => Tide.patch (move M m s) (Tide.attenuate (probe M m)))
      (dial hd hn he hg hl a b) unitCharge where
  unit i := by cases h : i.2.2.1 <;> norm_num [unitCharge,h,Local.polarity]
  swap s := Tide.patch_swap (Tide.attenuate_swap (c:=fun i => unitCharge (move M m s i)) (charged M m s))
  shift k i := near (seats a M) g k i

end SquareBlock
end Surface
end Plaquette
