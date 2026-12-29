module

public import Plaquette.MolRigWeight
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! The exact scale for the charged molecular pair after division by the partition function. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Mol
open scoped Plaquette.Seven

namespace Track
open Plaquette.Track Plaquette.Mol.Cellar Plaquette.Mol.Cellar.Wire Beads Harmonic
open Plaquette.Cellar.Wire (RouteMap tint)
open Molecule (Atom viaF endpt M corner)
variable {n r m : ℕ} {a b : Bool} {x y : Site n} {i j : Fin (r+1)}

variable {e f : Bond n} {p t : Leg n r} {u v : Point n r}

variable (hr : 2 ≤ r) {w : Freq (Leg n r)} {z : Current n}

open Matrix Tensor Crown
set_option synthInstance.maxSize 4096
variable (P : Tuning) {g C U d μ : ℝ} {i₀ j₀ : Copy m}

variable {δ R₀ σ ε X₀ a₀ : ℝ} {P : Tuning}
  (hP : Regular P (Plaquette.Track.Label m) (Copy m) δ R₀ σ)
  (F : Point n r → ℕ → Copy m)

def common (P : Tuning) (n m : ℕ) :=
  (reduced P (layout n hr) (Plaquette.Track.Label m) (Copy m) (Modes n r m) univ *
     Real.exp (energyShift P n r m))⁻¹

def scaleD (P : Tuning) := ampD P.l P.r ^ 2
def activity (P : Tuning) :=
  Mol.Cellar.Wire.electronic P (layout n hr) (allShifts m) (installAll n r m) F

include hP

theorem scaleD_pos : 0 < scaleD P := by
  have hh : 0 < ampD P.l P.r := by linarith [ampD_min hP.matchL hP.setting.reference]
  exact sq_pos_of_pos hh

theorem pay_pos (n : ℕ) :
    0 < reduced P (layout n hr) (Plaquette.Track.Label m) (Copy m) (Modes n r m) univ :=
  reduced_pos P (layout n hr) _ _ _ hP.linkX_nn _

theorem common_pos (n : ℕ) : 0 < common hr P n m :=
  inv_pos.mpr (mul_pos (pay_pos hr hP n) (Real.exp_pos _))

variable (hm : Fixed P r m C)
include hm

theorem target_loop (h : Veil.Source 0 0 z) :
    loops (hub P r m C) none P.β z = common hr P n m * activity hr F P univ z := by
  rw [common,activity,electronic_loop hr P _ _ _ h,
    physically hr P hm (neutral_one _) z,one_block,loops]
  have hp := (pay_pos hr hP n).ne'
  field_simp

theorem target_pair (hne : x ≠ y) (h : Veil.Source x y z) :
    pairWeight (hub P r m C) none P.β (corner r (F (joint r x) 0))
        (corner r (F (joint r y) 0)) x y z =
      scaleD P * common hr P n m * activity hr F P univ z := by
  rw [common,activity,electronic_pair hr P _ _ _ hP.length hne h,
    physically hr P hm (neutral_pair _ _ x y) z,physical_pair_pair,pairWeight,scaleD]
  have hp := (pay_pos hr hP n).ne'
  have hd : ampD P.l P.r ≠ 0 := by linarith [ampD_min hP.matchL hP.setting.reference]
  field_simp

end Track
end Mol
end Plaquette
