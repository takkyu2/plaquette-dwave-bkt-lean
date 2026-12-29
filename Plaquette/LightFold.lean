module

public import Plaquette.LightUnit
public import Plaquette.LightBinom
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Expand the powers of the half-frequency cosine with coefficients indexed by ordinary natural numbers. -/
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

def box (x : Cycle d) := (1+C x)/2

theorem box_sum (x y : Cycle d) :
    ((C x+C y)/2)^2 = box (x+y)*box (x-y) := by
  rw [box,box,C_add,C_sub]
  linarith only [congrArg (fun t => t * (S y)^2) (circle x),
    congrArg (fun t => C x ^2 * t) (circle y),circle y]

theorem C_sum (x : Cycle d) : (C x:ℂ) = (e x + e (-x))/2 := by
  rw [e_neg]
  apply Complex.ext
  · simp [C]
  · simp

theorem box_eq (x : Cycle d) : (box x:ℂ) = (e x + 1)^2 * e (-x)/4 := by
  have he : e x * e (-x) = 1 := by rw [← e_add,add_neg_cancel,e_zero]
  unfold box
  push_cast
  rw [C_sum]
  linear_combination (-(e x+2)/4)*he

theorem char_pow (x : Cycle d) (j : ℕ) : e x ^ j = e (x*(j:Cycle d)) := by
  rw [mul_comm,← nsmul_eq_mul]
  exact (AddChar.map_nsmul_eq_pow ZMod.stdAddChar j x).symm

def shift (d j p : ℕ) := (p:Cycle d) - j
def coefficient (j p : ℕ) : ℂ := ((2*j).choose p:ℂ) / 4^j

theorem box_power (x : Cycle d) (j : ℕ) :
    (box x:ℂ)^j =
      ∑ p ∈ range (2*j+1), coefficient j p * e (x * shift d j p) := by
  rw [box_eq,div_pow,mul_pow,← pow_mul,add_pow,sum_mul]
  rw [div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro p _
  rw [one_pow,char_pow,char_pow,shift,mul_sub,sub_eq_add_neg,e_add,neg_mul,coefficient]
  ring

theorem shift_zero {j p : ℕ} (hj : j ≤ d) (hp : p ≤ 2*j) :
    shift d j p = 0 ↔ p = j := by
  rw [shift,sub_eq_zero]
  constructor
  · intro h
    have he := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt (by omega),ZMod.val_natCast_of_lt (by omega)] at he
  rintro rfl;rfl


end Light
end Crystal
end Plaquette
