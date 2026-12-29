module

public import Plaquette.FrostStatic
public import Plaquette.FrostTwist
public import Plaquette.SquareUnscaled
public import Plaquette.AuroraOrder
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The unscaled probe is exactly the symmetric electronic time average. -/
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

open Crystal.Light (vol vol_pos)
variable (S : Solid n) (hd : 0 < d)

theorem reading (β δ g : ℝ) (K m : ℕ) :
    Rose.signal (Rose.obs (Bins.run ((S.transfer hd).total g) β δ) (circle K m)
      (ink S.l δ stage) (Fold.Z S hd g β)) (probe S.l δ K m) =
    Q S hd g β δ K m (spread n d) := by
  have he : Rose.flatLine n d (probe S.l δ K m) false =
      pencil S.l δ (spread n d) := by
    funext j
    rw [Rose.flatLine,probe,pencil,mul_comm]
    rfl
  rw [Rose.signal,he,SquareBlock.two,Q,← measure_eq S hd]
  rfl

theorem signal (he : Even d) (hl : 10^24 ≤ d) (hg : 0 < g) (hi : g ≤ 1/10^1000)
    (hb : 0 < β) (hc : Light.Aurora.start n d ≤ β*g^2) (hm : Mesh m δ)
    {w : ℝ} (h : Tide.Budget n d (Optic.unit m δ) g β R K w) :
    0.0007 ≤ Rose.signal (Rose.obs (Bins.run ((S.transfer hd).total g) β δ) (circle K m)
      (ink S.l δ stage) (Fold.Z S hd g β)) (probe S.l δ K m) := by
  rw [reading S hd]
  exact lower hm h (S.data hd) (S.transfer hd) hg hi hb
    (by linarith only [hc,Light.Aurora.hot n d]) (S.warm_east hd he hl hg hi hb hc)

end Mol.Dimer.Fold.Frost
end Plaquette
