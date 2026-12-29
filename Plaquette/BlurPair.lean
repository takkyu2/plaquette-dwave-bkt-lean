module

public import Plaquette.BlurPower
public import Plaquette.FarLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! The spatial cutoff is a probability kernel. Passing to the electron pair loses only a diagonal atom. -/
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

namespace Blur
variable {k : ℕ} {x : ℝ}

variable [NeZero n]

theorem row (k : ℕ) (x : Grid n d) : ∑ y, back (low k) (x-y) = 1 :=
  (Equiv.sum_comp (Equiv.subLeft x) (back (low k))).trans (back_low_total ..)

theorem total (k n d : ℕ) [NeZero n] : ∑ x : Grid n d, ∑ y, back (low k) (x-y) = vol n d := by
  simp only [row,sum_const,card_univ,nsmul_eq_mul,mul_one,vol]

theorem monotone {B C : Table n d} (k : ℕ) (h : ∀ x y, B x y ≤ C x y) :
    mass (low k) (spectral B) ≤ mass (low k) (spectral C) := by
  rw [trace_formula,trace_formula]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (h ..)
    (back_low_nn ..)

theorem compare {B C : Table n d} {u r : ℝ} (k : ℕ)
    (h : ∀ x y, r*B x y - u - (if x = y then 1 else 0) ≤ C x y) :
    r*mass (low k) (spectral B) - (u + back (low k) (0 : Grid n d))*vol n d ≤
      mass (low k) (spectral C) := by
  refine le_trans ?_ (monotone (B:=fun x y => r*B x y - u - (if x = y then 1 else 0)) k h)
  rw [trace_formula,trace_formula]
  have he (x y : Grid n d) :
      back (low k) (x-y) * (r * B x y - u - (if x = y then 1 else 0)) =
      r*(back (low k) (x-y)*B x y) - u*back (low k) (x-y) -
        if x = y then back (low k) (x-y) else 0 := by
    split <;> ring
  simp only [he,sum_sub_distrib,← mul_sum,row,sum_ite_eq,mem_univ,ite_true,sub_self,
    sum_const,nsmul_eq_mul,card_univ,vol]
  exact le_of_eq (by ring)

end Blur

end Light
end Crystal
end Plaquette
