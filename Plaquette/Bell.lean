module

public import Plaquette.ColdTrial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! A two-site unnormalized Bell projector and its three-site contraction. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


variable {κ : Type} [Fintype κ] [DecidableEq κ]

variable {L R F : Rep κ}


def bUnit (L R : Rep κ) (a b : Bool) := axes L R (a,a) (b,b)

def bell (L R : Rep κ) :=
  bUnit L R false false + bUnit L R true true - bUnit L R false true - bUnit L R true false

variable (h : Apart L R)
include h

theorem bUnit_rev (a b : Bool) : bUnit L R a b = bUnit R L a b :=
  (h.left (unit_even a b) _).eq

theorem bell_rev : bell L R = bell R L := by simp only [bell,bUnit_rev h]

theorem bUnit_tr (a b : Bool) : (bUnit L R a b)ᵀ = bUnit L R b a := axes_tr h _ _

theorem bell_tr : (bell L R)ᵀ = bell L R := by
  simp only [bell,transpose_sub,transpose_add,bUnit_tr h]
  abel

theorem bUnit_mul (a b c d : Bool) :
    bUnit L R a b * bUnit L R c d = if b = c then bUnit L R a d else 0 := by
  simp only [bUnit,axes]
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (R.atSite _),(h.left (unit_even _ _) _).symm.eq,
    Matrix.mul_assoc (L.atSite _) (R.atSite _),← map_mul,unit_mul,← Matrix.mul_assoc,
    ← map_mul,unit_mul]
  split <;> simp

theorem bell_sq : bell L R * bell L R = (2:ℝ) • bell L R := by
  simp only [bell,mul_add,add_mul,mul_sub,sub_mul,bUnit_mul h]
  norm_num
  module

omit h in
theorem bUnit_act (a b c d : Bool) :
    L.atSite (unit a b) * bUnit L R c d =
    if b = c then axes L R (a,c) (d,d) else 0 := by
  simp only [bUnit,axes,← Matrix.mul_assoc,← map_mul,unit_mul]
  split <;> simp

theorem bUnit_center (a b c d e f : Bool) :
    bUnit L R a b * (L.atSite (unit c d) * bUnit L R e f) =
      if b = c ∧ d = e ∧ b = e then bUnit L R a f else 0 := by
  rw [bUnit_act]
  by_cases hs : d = e
  · rw [ite_eq_left hs,bUnit,axes,axes]
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (R.atSite _),(h.left (unit_even _ _) _).symm.eq,
      Matrix.mul_assoc (L.atSite _) (R.atSite _),← map_mul,unit_mul,← Matrix.mul_assoc,
      ← map_mul,unit_mul]
    by_cases ht : b = c <;> by_cases hu : b = e <;> simp [ht,hu,hs,bUnit,axes] <;> split <;> simp
  · simp [hs]

theorem bell_center (a b : Bool) :
    bell L R * L.atSite (unit a b) * bell L R =
      if a = b then bell L R else 0 := by
  rw [Matrix.mul_assoc]
  cases a <;> cases b <;>
    simp only [bell,add_mul,sub_mul,show ∀ A B C D : Sq κ,
      A * (B * (C-D)) = A * (B*C)-A*(B*D) by intros; rw [mul_sub,mul_sub],
      show ∀ A B C D : Sq κ,
      A * (B * (C+D)) = A * (B*C)+A*(B*D) by intros; rw [mul_add,mul_add],
      bUnit_center h] <;> norm_num <;> abel

end Lattice
end Plaquette
