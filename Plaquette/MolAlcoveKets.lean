module

public import Plaquette.AlcovePeg
public import Plaquette.MolDuoSeat
public import Plaquette.MolTally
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

namespace Mol
open scoped Plaquette.Seven
open Matrix Tensor NormedSpace Mol.Cellar.Duo
open Plaquette.Alcove (mean mass State positive upper slice slice_proj weights leakage
  mean_one swap swap_identity minute)
namespace Alcove
variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
    {l : Levels} {U d β r : ℝ} {j k : ℤ}

theorem support {v : Vec} {z : ℝ} (h : numberOp *ᵥ v = z • v) (i : Fock Orb)
    (he : v i ≠ 0) : Seven.total i = z := by
  have hh := congrFun h i
  rw [numberOp,mulVec_diagonal,Pi.smul_apply,smul_eq_mul] at hh
  exact mul_right_cancel₀ he hh

theorem pin_shift (l : Levels) (a b : Bool) :
    Shift Seven.total (peg l a b) (Mol.count a - Mol.count b) := by
  intro i j h
  rw [peg,vecMulVec_apply] at h
  rw [support (number_ket _ _) i (left_ne_zero_of_mul h),
    support (number_ket _ _) j (right_ne_zero_of_mul h)]

theorem low_shift (l : Levels) : Shift Seven.total (low l) 0 := by
  rw [low_peg]
  exact Shift.sum fun i _ => by simpa using pin_shift l i i

theorem high_shift (l : Levels) : Shift Seven.total (high l) 0 := by
  have h₁ : Shift Seven.total (1:Op Orb) 0 := by
    intro s t hn
    by_cases h : s = t
    · rw [h,sub_self]
    · exact (hn (one_apply_ne h)).elim
  simpa [high,sub_eq_add_neg] using h₁.add ((low_shift l).smul (-1))

theorem drop_shift (l : Levels) (i : Fock Orb) :
    Shift Seven.total (drop l i) ((6-(i.card:ℤ):ℤ):ℝ) := by
  have ht : Shift Seven.total (vecMulVec (sUnit l) (Pi.single i 1)) (6-(i.card:ℝ)) := by
    intro x y h
    rw [vecMulVec_apply] at h
    have he : y = i := by
      by_contra hh
      exact h (by rw [Pi.single_eq_of_ne hh,mul_zero])
    rw [he,show Seven.total i = (i.card:ℝ) by rfl,support (s_charge l) x (left_ne_zero_of_mul h)]
  simpa [drop] using ht.mul (high_shift l)

end Alcove
end Mol
end Plaquette
