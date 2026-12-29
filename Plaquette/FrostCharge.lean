module

public import Plaquette.FrostCut
import Mathlib.Tactic.NormNum

/-! Pair charge at the twisted seam and neutrality at the other seam. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Mol.Dimer.Fold.Frost
open Matrix Tensor Plaquette.Lattice Surface Crystal Mirror Surface.Bins Mol.Optic
open scoped Plaquette.Seven Kronecker Matrix.Norms.L2Operator
set_option synthInstance.maxSize 4096
variable {n d R K N m : ℕ} {g β δ : ℝ} {X ι κ : Type}
    [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

open Surface.Phase
variable (S : Solid n)

theorem near (a : Fin n) (g δ : ℝ) (j : ℕ) (i : Label (Face a d) N m) :
    Shift (crossingMark a d N m j) (pairOp (circle N m) j (feed S a g δ i))
      (if i.1.1 then 0 else unitCharge i.2) := by
  have he : (if i.1.1 then 0 else unitCharge i.2) =
      -(if i.1.1 then 0 else electron i.2.2.1) + -(if i.1.1 then 0 else electron i.2.2.1) := by
    unfold unitCharge
    cases i.1.1 <;> cases i.2.2.1 <;> norm_num [Mol.polarity,electron]
  rw [he]
  apply Phase.pair_shift
  intro k z e h
  rw [feed_support S a i k z e h]
  rfl

variable (hd : 0 < d) (he : Even d) (hg : 0 < g)

def dial (w : Window N m δ β) (a : Fin n) (b : Cycle d) :
    Rose.Dial (cut S hd he hg w a b) := crossingMark a d N m

theorem charge (w : Window (R*K) m δ β) (a : Fin n) (b : Cycle d) :
    Rose.Charge (cut S hd he hg w a b)
      (fun s : Fin R => Tide.patch (move K m s) (Tide.attenuate (probe S.l δ K m)))
      (dial S hd he hg w a b) unitCharge where
  unit i := by cases h : i.2.1 <;> norm_num [unitCharge,h,Mol.polarity]
  swap s := Tide.patch_swap (Tide.attenuate_swap
    (c:=fun i => unitCharge (move K m s i)) (charged S.l δ s))
  shift k i := near S a g δ k i

end Mol.Dimer.Fold.Frost
end Plaquette
