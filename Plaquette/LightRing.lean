module

public import Plaquette.LightFold
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Only the central pair of character coefficients contributes below the first possible wrap. -/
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

theorem shift_pair {j p q : ℕ} (hj : 2*j ≤ d) (hp : p ≤ 2*j) (hq : q ≤ 2*j)
    (hs : shift d j p + shift d j q = 0) (ht : shift d j p - shift d j q = 0) :
    p = j ∧ q = j := by
  have e1 : (↑(p+q):Cycle d) = ↑(2*j) := by
    push_cast
    rw [shift,shift] at hs
    linear_combination hs
  have e2 : (p:Cycle d) = (q:Cycle d) := by
    rw [shift,shift] at ht
    linear_combination ht
  have f1 := congrArg ZMod.val e1
  have f2 := congrArg ZMod.val e2
  rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_natCast_of_lt (by omega)] at f1 f2
  omega

theorem pair_sum (p q : Cycle d) :
    ∑ x : Cycle d, ∑ y : Cycle d, e ((x+y)*p) * e ((x-y)*q) =
      (∑ x, e (x*(p+q))) * ∑ y, e (y*(p-q)) := by
  rw [sum_mul]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  rw [← e_add,← e_add]
  congr 1
  ring

theorem pair_zero {j p q : ℕ} (hj : 2*j ≤ d) (hp : p ≤ 2*j) (hq : q ≤ 2*j)
    (h : ¬ (p = j ∧ q = j)) :
    ∑ x : Cycle d, ∑ y : Cycle d, e ((x+y)*shift d j p) * e ((x-y)*shift d j q) = 0 := by
  rw [pair_sum,e_sum,e_sum]
  split_ifs with ha hb
  · exact (h (shift_pair hj hp hq ha hb)).elim
  all_goals simp

theorem two_sums {j : ℕ} (hj : 2*j ≤ d) :
    ∑ x : Cycle d, ∑ y : Cycle d, (box (x+y):ℂ)^j * (box (x-y):ℂ)^j =
      Fintype.card (Cycle d) * (Fintype.card (Cycle d):ℂ) * (u j:ℂ)^2 := by
  let R := range (2*j+1)
  let t (p q : ℕ) (x y : Cycle d) := coefficient j p * coefficient j q *
    (e ((x+y)*shift d j p) * e ((x-y)*shift d j q))
  have he (x y : Cycle d) : (box (x+y):ℂ)^j * (box (x-y):ℂ)^j =
      ∑ p ∈ R, ∑ q ∈ R, t p q x y := by
    rw [box_power,box_power,sum_mul]
    apply sum_congr rfl
    intro p _
    rw [mul_sum]
    exact sum_congr rfl fun q _ => by unfold t;ring
  have hf (x : Cycle d) : ∑ y, ∑ p ∈ R, ∑ q ∈ R, t p q x y =
      ∑ p ∈ R, ∑ q ∈ R, ∑ y, t p q x y := by
    rw [sum_comm]; exact sum_congr rfl fun p _ => sum_comm
  have hm (p q : ℕ) (hp : p ∈ R) (hq : q ∈ R) (h : ¬(p = j ∧ q = j)) :
      ∑ x, ∑ y, t p q x y = 0 := by
    simp only [t,← mul_sum,pair_zero hj (p:=p) (q:=q) (Nat.le_of_lt_succ (mem_range.mp hp))
      (Nat.le_of_lt_succ (mem_range.mp hq)) h,mul_zero]
  have hu : j ∈ R := mem_range.mpr (by omega)
  simp only [he,hf]
  rw [sum_comm]
  rw [sum_eq_single_of_mem j hu]
  · rw [sum_comm,sum_eq_single_of_mem j hu]
    · simp only [t,shift,sub_self,mul_zero,e_zero,mul_one,sum_const,card_univ,
        nsmul_eq_mul,coefficient,u,Nat.centralBinom]
      push_cast
      ring
    exact fun q hq h => hm _ _ hu hq (fun m => h m.2)
  intro p hp h
  rw [sum_comm]
  exact sum_eq_zero fun q hq => hm _ _ hp hq (fun m => h m.1)

theorem ring_average {j : ℕ} (hj : 2*j ≤ d) :
    ∑ x : Cycle d, ∑ y : Cycle d, ((C x+C y)/2)^(2*j) =
      Fintype.card (Cycle d) * (Fintype.card (Cycle d):ℝ) * (u j)^2 := by
  apply Complex.ofReal_injective
  simp only [pow_mul,box_sum,mul_pow]
  push_cast
  exact two_sums hj


end Light
end Crystal
end Plaquette
