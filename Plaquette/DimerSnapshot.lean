module

public import Plaquette.DimerLabel
public import Plaquette.OpticStill
public import Plaquette.DimerHarvest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! Centered unscaled electronic pair and its short-time comparison with the measured bare correlation. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven Matrix.Norms.L2Operator
open Matrix Tensor Plaquette.Lattice
open Mol.Cellar

namespace Dimer
open Crystal Mirror
open Crystal (step)
set_option synthInstance.maxSize 4096
variable {κ : Type} [Fintype κ] [DecidableEq κ] {n d : ℕ}

namespace ArrayData
variable (A : ArrayData κ n d)


open Time Optic
variable [Nonempty κ] (F : A.net.Transfer) {g δ t β : ℝ} {m : ℕ}

def exposure (H : Sq κ) (m : ℕ) (δ : ℝ) (x : Grid n d) :=
  centered H (Optic.length m δ) (A.pairShot H m δ x)

theorem exposure_sym (g : ℝ) (m : ℕ) (δ : ℝ) (x : Grid n d) :
    (A.exposure (F.total g) m δ x)ᵀ = A.exposure (F.total g) m δ x := by
  rw [exposure,centered_tr (F.total_sym _),(A.pairShot_tr (F.total_sym g) m δ x).eq]

theorem exposure_replace (hg : 0 ≤ g) (hi : g ≤ 1/10^120)
    (hm : Optic.Mesh m δ) (x : Grid n d) :
    Held (F.total g) (2088*Optic.unit m δ) (1/10^55)
      (A.exposure (F.total g) m δ x - A.east x) := by
  have hh : Optic.unit m δ = 10^20/80 := by rw [Optic.unit,hm.span_eq]
  have hr : (10:ℝ)^18 ≤ 2048*Optic.unit m δ := by rw [hh];norm_num
  have hu : 2048*Optic.unit m δ ≤ 10^23 := by rw [hh];norm_num
  rw [show 2088*Optic.unit m δ = 2048*Optic.unit m δ+Optic.length m δ/2 by
    rw [Optic.unit];ring]
  exact held_of_error (A.pairShot_replace F hg hi hr hu hm x)

theorem near_move (hg : 0 ≤ g) (hi : g ≤ 1/10^120)
    (ht : 0 ≤ t) (hs : t ≤ 10^23) (hb : t ≤ β) (x y : Grid n d) :
    |A.bare (F.avg g β) x y - Time.pair (F.total g) β t (A.east x) (A.east y)| ≤ 1/10^88 := by
  have hx := ((east_move F hg hi ht hs (x,false)).plus (east_move F hg hi ht hs (x,true))).smul (1/2)
  have he : Estimate (F.total g) t (1/10^89)
      (heat (F.total g) t * A.east x - A.east x * heat (F.total g) t) := by
    rw [east,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul,← smul_sub,
      add_sub_add_comm]
    exact hx.mono (by norm_num)
  exact (shift_error (F.total_sym _) he (A.east_norm y) hb).trans (by norm_num)

end ArrayData

end Dimer
end Mol
end Plaquette
