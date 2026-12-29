module

public import Plaquette.RigWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The scalar for the loop and pair coefficients is the same and strictly positive. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Track
open Cellar Wire Square Beads Harmonic
variable {n r m q : ℕ} {a b : Bool} {x y : Site n} {i j : Fin (r+1)}

variable {e f : Bond n} {p t : Leg n r} {u v : Point n r}

variable (hr : 2 ≤ r) {w : Freq (Leg n r)} {z : Current n}

open Matrix Tensor Plaquette.Lattice Crown
set_option synthInstance.maxSize 4096
variable (hm : 2*q+1 < m+1) (P : Tuning) {g lam U d μ : ℝ} {i₀ j₀ : Copy m}

variable {δ R₀ σ ε X₀ a₀ : ℝ} {P : Tuning}
  (hP : Regular P (Label m) (ShiftSet q) δ R₀ σ)
  (F : Point n r → ℕ → Copy m)

def common (P : Tuning) (n m q : ℕ) :=
  (reduced P (layout n hr) (Label m) (ShiftSet q) (Modes n r m) univ *
     Real.exp (energyShift P n r m q))⁻¹

def scaleD (P : Tuning) := ampD P.l P.r ^ 2
def activity (P : Tuning) :=
  Wire.electronic P (layout n hr) (offsets hm) (installAll n r m) F

include hP

theorem scaleD_pos : 0 < scaleD P := by
  have hh : 0 < ampD P.l P.r := by linarith [ampD_min hP.matchL hP.setting]
  exact sq_pos_of_pos hh

theorem pay_pos (n : ℕ) :
    0 < reduced P (layout n hr) (Label m) (ShiftSet q) (Modes n r m) univ :=
  reduced_pos P (layout n hr) _ _ _ hP.linkX_nn _

theorem common_pos (n : ℕ) : 0 < common hr P n m q :=
  inv_pos.mpr (mul_pos (pay_pos hr hP n) (Real.exp_pos _))

theorem target_loop (h : Veil.Source 0 0 z) :
    loops (hub P r m q) none P.β z = common hr P n m q * activity hr hm F P univ z := by
  rw [common,activity,electronic_loop hr P _ _ _ h,
    physically hr hm P (neutral_one _) z,one_block,loops]
  have hp := (pay_pos hr hP n).ne'
  field_simp

theorem target_pair (hne : x ≠ y) (h : Veil.Source x y z) :
    pairWeight (hub P r m q) none P.β (corner r (F (joint r x) 0))
        (corner r (F (joint r y) 0)) x y z =
      scaleD P * common hr P n m q * activity hr hm F P univ z := by
  rw [common,activity,electronic_pair hr P _ _ _ hP.length hne h,
    physically hr hm P (neutral_pair _ _ x y) z,physical_pair_pair,pairWeight,scaleD]
  have hp := (pay_pos hr hP n).ne'
  have hd : ampD P.l P.r ≠ 0 := by linarith [ampD_min hP.matchL hP.setting]
  field_simp

end Track
end Plaquette
