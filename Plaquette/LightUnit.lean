module

public import Plaquette.Dirichlet
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Real and imaginary parts of the cyclic character on an even ring. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crystal
namespace Light
open Filter Topology Real

open scoped ComplexConjugate
set_option synthInstance.maxSize 4096
variable {n d : ℕ}

abbrev e (x : Cycle d) := ZMod.stdAddChar x
def C (x : Cycle d) := (e x).re
def S (x : Cycle d) := (e x).im

theorem e_add (a b : Cycle d) : e (a+b) = e a*e b := AddChar.map_add_eq_mul _ _ _
@[simp] theorem e_zero : e (0 : Cycle d) = 1 := AddChar.map_zero_eq_one _
theorem e_inj : Function.Injective (e (d:=d)) := ZMod.injective_stdAddChar
theorem e_unit (x : Cycle d) : ‖e x‖ = 1 := Circle.norm_coe _

theorem e_neg (x : Cycle d) : e (-x) = conj (e x) := by
  apply mul_left_cancel₀ (show e x ≠ 0 from norm_ne_zero_iff.mp (by rw [e_unit]; norm_num))
  rw [← e_add,add_neg_cancel,e_zero,Complex.mul_conj,← Complex.sq_norm,e_unit]
  simp

theorem circle (x : Cycle d) : C x^2 + S x^2 = 1 := by
  have h := Complex.sq_norm_sub_sq_re (e x)
  rw [e_unit] at h
  unfold C S
  linarith only [h]

theorem abs_C (x : Cycle d) : |C x| ≤ 1 :=
  (Complex.abs_re_le_norm (e x)).trans_eq (e_unit x)
theorem abs_S (x : Cycle d) : |S x| ≤ 1 :=
  (Complex.abs_im_le_norm (e x)).trans_eq (e_unit x)

@[simp] theorem C_zero : C (0 : Cycle d) = 1 := by simp [C]
@[simp] theorem S_zero : S (0 : Cycle d) = 0 := by simp [S]

theorem C_eq_one {x : Cycle d} : C x = 1 ↔ x = 0 := by
  constructor
  · intro h
    have hs := circle x
    rw [h] at hs
    have he : S x = 0 := by nlinarith only [hs]
    apply e_inj
    rw [e_zero]
    exact Complex.ext h he
  rintro rfl;exact C_zero

@[simp] theorem C_neg (x : Cycle d) : C (-x) = C x := by rw [C,e_neg,Complex.conj_re]; rfl
@[simp] theorem S_neg (x : Cycle d) : S (-x) = -S x := by rw [S,e_neg,Complex.conj_im]; rfl

theorem C_add (x y : Cycle d) : C (x+y) = C x*C y - S x*S y := by
  rw [C,e_add,Complex.mul_re];rfl
theorem S_add (x y : Cycle d) : S (x+y) = C x*S y + S x*C y := by
  rw [S,e_add,Complex.mul_im];rfl
theorem C_sub (x y : Cycle d) : C (x-y) = C x*C y + S x*S y := by
  simp [sub_eq_add_neg,C_add]
theorem S_sub (x y : Cycle d) : S (x-y) = S x*C y - C x*S y := by
  rw [sub_eq_add_neg,S_add,C_neg,S_neg];ring

def half (d : ℕ) := (↑(d+1) : Cycle d)

theorem e_half (d : ℕ) : e (half d) = -1 := by
  have hh : half d + half d = 0 := by
    rw [half,← Nat.cast_add,← two_mul,ZMod.natCast_self]
  have ht : half d ≠ 0 := by
    intro h
    have hs := congrArg ZMod.val h
    rw [half,ZMod.val_natCast_of_lt (by omega),ZMod.val_zero] at hs
    omega
  have he : e (half d) ≠ 1 := by rw [← e_zero (d:=d)]; exact e_inj.ne ht
  exact (sq_eq_one_iff.mp (by rw [sq,← e_add,hh,e_zero])).resolve_left he

theorem C_half (x : Cycle d) : C (x+half d) = -C x := by simp [C,e_add,e_half]

theorem e_sum (x : Cycle d) :
    ∑ y, e (y*x) = if x = 0 then (Fintype.card (Cycle d):ℂ) else 0 := by
  simpa only [Nat.cast_ite,Nat.cast_zero] using
    AddChar.sum_mulShift x (ZMod.isPrimitive_stdAddChar _)


end Light
end Crystal
end Plaquette
