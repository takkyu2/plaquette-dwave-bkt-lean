module

public import Plaquette.LogWork
public import Plaquette.StarGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-! Unit translations of a spatially spread packet and the exact cost of moving it. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Crystal
namespace Sheet
open Flow
set_option synthInstance.maxSize 4096


variable {d k j : ℕ}


def sendPad (x : Board d) (k : ℕ) (a : Fin 2) : Pipes d :=
  fun i => if i = a then pad x k else 0

theorem rho_plus (x i : Cycle d) (k : ℕ) : rho (x+1) k (i+1) = rho x k i := by
  have he (j : ℕ) : loc (x+1) k j = loc x k j + 1 := by unfold loc; abel
  simp only [rho,launch,atomAt,he,add_left_inj]

theorem move_pad (x i : Board d) (a : Fin 2) (k : ℕ) :
    pad (step a x) k (step a i) = pad x k i := by
  fin_cases a <;> simp [step,pad,field,rho_plus]

theorem pad_lane (x : Board d) (k : ℕ) (a : Fin 2) :
    Current (pad x k - pad (step a x) k) (sendPad x k a) := by
  intro f
  have hp := sum_forward a (fun i => pad (step a x) k i * f i)
  simp only [move_pad] at hp
  rw [action,sum_eq_single_of_mem a (mem_univ _)]
  · simp only [inner,sendPad,ite_true,grad,Pi.sub_apply,mul_sub,sub_mul,sum_sub_distrib,hp]
  · intro i _ hi
    simp only [sendPad,ite_eq_right hi,inner,Pi.zero_apply,zero_mul,sum_const_zero]

theorem lane_price (x : Board d) (k : ℕ) (a : Fin 2) :
    action (sendPad x k a) (sendPad x k a) ≤ (size d k)⁻¹ ^ 2 := by
  rw [action,sum_eq_single_of_mem a (mem_univ _)]
  · simpa only [inner,sendPad,ite_true] using pad_dot x k k
  · intro i _ hi
    simp only [sendPad,ite_eq_right hi,inner,Pi.zero_apply,zero_mul,sum_const_zero]

theorem Current.flip {w v : Signal d} {X : Pipes d}
    (h : Current (w-v) X) : Current (v-w) (-X) := by
  intro f; have he := h f
  simp only [action,inner,Pi.neg_apply,Pi.sub_apply,neg_mul,sub_mul,sum_sub_distrib,
    sum_neg_distrib] at he ⊢
  rw [he,neg_sub]

theorem Current.chain {w v t : Signal d} {X Y : Pipes d}
    (h : Current (w-v) X) (h' : Current (v-t) Y) : Current (w-t) (X+Y) := by
  intro f
  rw [action_add,h f,h' f]
  simp only [inner,Pi.sub_apply,sub_mul,sum_sub_distrib]
  abel

theorem action_flip (X : Pipes d) : action (-X) (-X) = action X X := by
  simp [action,inner]

end Sheet

end Crystal
end Plaquette
