module

public import Plaquette.RoseCross
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Uniform control of sums of quadratic remainders. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Tensor
namespace Rose
set_option synthInstance.maxSize 4096

variable {I : Type} [Fintype I] [DecidableEq I]

variable {d : ℕ} {S : Type} [Fintype S]
open Crystal
open Flow (length length_pos length_card)

variable {φ : Form I} {U : S → Planes I d} {B w : ℝ}

variable {C : ℝ}


namespace Input
variable (h : Input φ U B C w)
include h

theorem fault_mem (s : Finset (Cycle d)) : (∑ i ∈ s, fault U i) ∈ h.psd.space :=
  h.psd.space.sum_mem fun i _ => h.psd.fault_mem i

theorem remainder (i : Cycle d) :
    sep φ (fault U i) (fault U i) ≤ (C+B)*(w*w)*(w*w)*Fintype.card S := by
  rw [sep_eq]
  have hx (r : S) : Cost (h.tests r) (fault U i r) (w*w) := (h.tests r).defect i
  linarith only [h.fault_bound i,(abs_le.mp (h.diag hx)).1]

theorem errors (s : Finset (Cycle d)) :
    sep φ (∑ i ∈ s, fault U i) (∑ i ∈ s, fault U i) ≤
      (C+B)*(B*B)*(w*w)*Fintype.card S := by
  rcases h.small with hL|hL
  case inr =>
    rw [sep_trivial]
    have hx := h.hc
    have hy := h.hb
    have hw := h.hw
    positivity
  have hc : (s.card : ℝ) ≤ length d := by rw [← length_card]; exact_mod_cast card_le_univ _
  have hs := (mul_le_mul_of_nonneg_right hc h.hw).trans hL
  have hw := h.hw
  have hB := h.hb
  have hC := h.hc
  refine (h.psd.avg s (fault U) fun i _ => h.psd.fault_mem i).trans ?_
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => h.remainder i)
    (Nat.cast_nonneg s.card)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have ht := mul_self_le_mul_self (by positivity) hs
  convert mul_le_mul_of_nonneg_right ht
    (show 0 ≤ (C+B)*(w*w)*Fintype.card S by positivity) using 1 <;> ring

end Input

end Rose
end Surface
end Plaquette
