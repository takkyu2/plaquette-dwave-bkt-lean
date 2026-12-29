module

public import Plaquette.PressPad
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-! Shifted centers and their reversal on a torus. The two trial weights have the same center of symmetry. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Crystal
namespace Sheet
open Flow
set_option synthInstance.maxSize 4096


variable {d k j : ℕ}


theorem rho_turn {x y i j : Cycle d} (h : x + y = i + j) (hk : k ≤ d+1) :
    rho x k i = rho y k j := by
  rcases hk.eq_or_lt with rfl|hk
  · rw [rho_end,rho_end]
  have hh : k ≤ d := by omega
  rw [rho,rho,launch,launch,count_of_le hh]
  rw [← sum_range_reflect _ (2*k+1)]
  refine sum_congr rfl fun a ha => ?_
  have hl : loc x k (2*k+1-1-a) + loc y k a = i + j := by
    have hu := mem_range.mp ha
    rw [loc,loc,show 2*k+1-1-a = 2*k-a by omega,Nat.cast_sub (by omega),← h]
    push_cast; ring
  have ht : loc x k (2*k+1-1-a) = i ↔ loc y k a = j := by
    constructor
    · intro he; rw [he] at hl; exact add_left_cancel hl
    · intro he; rw [he] at hl; exact add_right_cancel hl
  simp only [atomAt,ht]

theorem pad_turn {x y i j : Board d} (h : x + y = i + j) (hk : k ≤ d+1) :
    pad x k i = pad y k j := by
  rw [pad,pad,field,field,rho_turn (congrFun h 0) hk,rho_turn (congrFun h 1) hk]

def shifted (x y : Board d) (k : ℕ) (z : Board d) : Signal d :=
  splitPad (x+z) (y+z) k

def hinge (x y i j : Board d) := Equiv.subLeft (i+j-x-y)

theorem shifted_turn (x y i j z : Board d) (hk : k ≤ d+1) :
    shifted x y k z i = -shifted x y k (hinge x y i j z) j := by
  have h₁ : (x+z)+(y+hinge x y i j z) = i+j := by rw [hinge,Equiv.subLeft_apply]; abel
  have h₂ : (y+z)+(x+hinge x y i j z) = i+j := by rw [hinge,Equiv.subLeft_apply]; abel
  simp only [shifted,splitPad,Pi.sub_apply,pad_turn h₁ hk,pad_turn h₂ hk,neg_sub]

theorem shifted_comm (x y i j : Board d) (hk : k ≤ d+1) {l : ℕ} (hl : l ≤ d+1) :
    (∑ z, shifted x y k z i * shifted x y l z j) =
      ∑ z, shifted x y l z i * shifted x y k z j := by
  conv_rhs => rw [← Equiv.sum_comp (hinge x y i j)]
  refine sum_congr rfl fun z _ => ?_
  rw [shifted_turn x y i j z hk,shifted_turn x y j i z hl,
    show hinge x y j i = hinge x y i j by rw [hinge,hinge,add_comm j i]]
  ring

end Sheet

end Crystal
end Plaquette
