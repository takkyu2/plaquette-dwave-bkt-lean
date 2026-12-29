module

public import Plaquette.BlurPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! A uniform upper bound for the peak of the finite-time averaging kernel, using only the quantum trace. -/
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

theorem slow_decay {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1) (j : ℕ) :
    (j+1:ℝ)*a^j*(1-a) ≤ 1-a^(j+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have ht := mul_le_mul_of_nonneg_left hb (pow_nonneg ha j)
    rw [← pow_succ,mul_one] at ht
    have hv := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hb))
      (show 0 ≤ (j:ℝ)+1 by positivity)
    rw [Nat.cast_succ,pow_succ _ (j+1)]
    linarith only [ih,hv]

theorem low_sqrt {ε : ℝ} (he : 0 < ε) (hk : 2 ≤ ((k:ℝ)+1)*ε^2) (h : |x| ≤ 1) :
    window x ^ k * scale x ≤ ε := by
  obtain ⟨ha,hb⟩ := range_window h
  have hh := slow_decay ha hb k
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ (0:ℕ)) he.le
  rw [mul_pow,scale_sq h]
  have ht := mul_le_of_le_one_right (pow_nonneg ha k) (pow_le_one₀ ha hb : window x ^ k ≤ 1)
  apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ)+1 by positivity)
  rw [sq]
  have hw : 1-x = 2*(1-window x) := by rw [window];ring
  rw [hw]
  linarith only [hh,hk,pow_nonneg ha (k+1),mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hb)) (show 0 ≤ (k:ℝ)+1 by positivity)]

variable [NeZero n]
theorem low_value {ε : ℝ} (he : 0 < ε) (hk : 2 ≤ ((k:ℝ)+1)*ε^2) (u : Grid n d) :
    low k (speed u) ≤ (if u = 0 then 1 else 0) + ε*weight (speed u) := by
  by_cases hz : u = 0
  · norm_num [hz,low,speed_origin,window,weight,scale]
  have hw := mul_le_mul_of_nonneg_right (low_sqrt he hk (speed_bound u)) (weight_nn (speed_bound u))
  rw [mul_assoc,mul_comm (scale _),(scale_gates (speed_bound u)).1,mask,
    ite_eq_right (mt speed_one.mp hz)] at hw
  rw [ite_eq_right hz,zero_add,low,pow_succ]
  exact hw

theorem peak {ε : ℝ} (he : 0 < ε) (hk : 2 ≤ ((k:ℝ)+1)*ε^2)
    (hn : 2 ≤ n) (hu : n ≤ 3) (hd : 10^24 ≤ d) (x : Grid n d) :
    back (low k) x ≤ (vol n d)⁻¹ + ε := by
  have hh (u : Grid n d) : low k (speed u)*C (phase u x) ≤
      (if u = 0 then 1 else 0) + ε*weight (speed u) :=
    (mul_le_of_le_one_right (low_nonneg k (speed_bound u)) (abs_le.mp (abs_C _)).2).trans
      (low_value he hk u)
  have ht := sum_le_sum (s:=univ) fun u _ => hh u
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true,← mul_sum] at ht
  refine (div_le_div_of_nonneg_right ht (vol_pos _ _).le).trans ?_
  rw [add_div,one_div,mul_div_assoc,← diag]
  linarith only [mul_le_mul_of_nonneg_left (diag_bound hn hu hd) he.le,he]

end Blur

end Light
end Crystal
end Plaquette
