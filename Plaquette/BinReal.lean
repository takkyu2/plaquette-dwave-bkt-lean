module

public import Plaquette.BinReading
public import Plaquette.HeatLoop
public import Plaquette.ClockCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

/-! The two disconnected time stamps give exactly the normalized two-point function. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Matrix Tensor Mirror
open scoped Matrix.Norms.L2Operator
open Plaquette.Lattice Plaquette.Lattice.Time Mol.Optic
open NormedSpace Filter Topology
set_option synthInstance.maxSize 4096
variable {κ : Type} [Fintype κ] [DecidableEq κ]

namespace Bins
variable {N m : ℕ} {β δ : ℝ}

theorem center_run (H : Sq κ) (m : ℕ) (δ : ℝ) (X : Sq κ) :
    bracketed (Mol.Optic.unit m δ • H) (-40) X = centered H (length m δ) X := by
  simp only [bracketed,centered,buffer,heat_scale]
  rw [show -40 * Mol.Optic.unit m δ = -(length m δ)/2 by rw [Mol.Optic.unit];ring]

theorem around_center (H X Y : Sq κ) (t β : ℝ) (hm : Mol.Optic.Mesh m δ) :
    around (Mol.Optic.unit m δ • H) (β/Mol.Optic.unit m δ) t X Y / partition H β =
      Time.pair (Mol.Optic.unit m δ • H) (β/Mol.Optic.unit m δ) t
        (centered H (length m δ) X) (centered H (length m δ) Y) := by
  let s := Mol.Optic.unit m δ
  have he := shift_loop (s • H) X Y (β/s) (β/s-t) t (-40)
  have hz : partition (s • H) (β/s) = partition H β := by
    rw [partition,heat_scale,div_mul_cancel₀ _ hm.upos.ne'];rfl
  unfold s at he hz
  rw [center_run,center_run,show (2:ℝ)*(-40) = -80 by norm_num,← sub_eq_add_neg,← sub_eq_add_neg] at he
  rw [loopTrace,loopTrace,hz] at he
  rw [Time.pair,hz]
  exact he.symm

end Bins
end Surface
end Plaquette
