module

public import Plaquette.AlcoveLeak
public import Plaquette.DuoSeat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing

/-! Exact charges of the local replacement and relaxation operators. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

open Matrix Tensor NormedSpace Local Cellar.Duo
namespace Alcove
variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
    {l : Levels} {U d β r : ℝ} {j k : ℤ}

theorem support {v : Vec} {z : ℝ} (h : electrons.mat *ᵥ v = z • v) (i : Fock Orb)
    (he : v i ≠ 0) : charge ones i = z := by
  have hh := congrFun h i
  rw [electron_diag,mulVec_diagonal,Pi.smul_apply,smul_eq_mul] at hh
  exact mul_right_cancel₀ he hh

theorem pin_shift (l : Levels) (a b : Bool) :
    Shift (charge ones) (peg l a b) (Local.count a - Local.count b) := by
  intro i j h
  rw [peg,vecMulVec_apply] at h
  rw [support (number_ket _ _) i (left_ne_zero_of_mul h),
    support (number_ket _ _) j (right_ne_zero_of_mul h)]

theorem low_shift (l : Levels) : Shift (charge ones) (low l) 0 := by
  rw [low_peg]
  exact Shift.sum fun i _ => by simpa using pin_shift l i i

theorem high_shift (l : Levels) : Shift (charge ones) (high l) 0 := by
  have h₁ : Shift (charge ones) (1:Op Orb) 0 := by
    intro s t hn
    by_cases h : s = t
    · rw [h,sub_self]
    · exact (hn (one_apply_ne h)).elim
  simpa [high,sub_eq_add_neg] using h₁.add ((low_shift l).smul (-1))

theorem drop_shift (l : Levels) (i : Fock Orb) :
    Shift (charge ones) (drop l i) ((2-(i.card:ℤ):ℤ):ℝ) := by
  have ht : Shift (charge ones) (vecMulVec (sUnit l) (Pi.single i 1)) (2-(i.card:ℝ)) := by
    intro x y h
    rw [vecMulVec_apply] at h
    have he : y = i := by
      by_contra hh
      exact h (by rw [Pi.single_eq_of_ne hh,mul_zero])
    rw [he,charge_one i,support (s_charge l) x (left_ne_zero_of_mul h)]
  simpa [drop] using ht.mul (high_shift l)

end Alcove
end Plaquette
