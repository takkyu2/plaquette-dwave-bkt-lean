module

public import Plaquette.OneCurrent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr

/-! Overlapping nested currents. The larger window restricts to the same affine profile. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Crystal
namespace Flow
set_option synthInstance.maxSize 4096


variable {d : ℕ}


variable {j k : ℕ}

theorem slope_sum (k : ℕ) :
    (∑ i ∈ range (2*k+2), slope k i ^ 2) =
      2*((k:ℝ)+1)*((2*k+1)*(2*k+3))/3 := by
  let F (i : ℕ) := ((2*(i:ℝ)-2*k-2)^3 - 2*i)/6
  have he (i : ℕ) : slope k i ^ 2 = F (i+1) - F i := by
    unfold slope F; push_cast; ring
  simp only [he,sum_range_sub]
  unfold F; push_cast; ring

theorem send_at (x : Cycle d) (hj : j ≤ k) (hk : k ≤ d) {i : ℕ} (hi : i ∈ range (2*j+2)) :
    send x k (loc x (j+1) i) = pref d k * slope j i := by
  have hc : ((k-j:ℕ) : Cycle d) = (k:Cycle d)-j := Nat.cast_sub hj
  have hp : loc x (j+1) i = loc x (k+1) (i+(k-j)) := by
    simp only [loc,Nat.cast_add,Nat.cast_one,hc]
    abel
  have hh := mem_range.mp hi
  rw [hp,send,launch_at _ _ _ _ (by omega) (by omega)]
  congr 1
  unfold slope; rw [Nat.cast_add,Nat.cast_sub hj]; ring

theorem send_dot (x : Cycle d) (hj : j ≤ k) (hk : k ≤ d) :
    (∑ y, send x j y * send x k y) =
      pref d j * pref d k * (2*((j:ℝ)+1)*((2*j+1)*(2*j+3))/3) := by
  rw [send,launch_pair,← slope_sum,Finset.mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [send_at x hj hk hi]; ring

def share (j k : ℕ) := 2*((j:ℝ)+1)/(3*((2*k+1)*(2*k+3)))

theorem send_cap (x : Cycle d) (hj : j ≤ k) (hk : k ≤ d) :
    (∑ y, send x j y * send x k y) ≤ share j k := by
  rw [send_dot x hj hk]
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul (pref_le d j) (pref_le d k)
    (pref_pos _ _).le (by positivity)) (by positivity))
  unfold share
  field_simp; exact le_rfl

theorem rho_dot (x : Cycle d) (j k : ℕ) :
    (∑ y, rho x j y * rho x k y) ≤ (size d k)⁻¹ := by
  have he := sum_le_sum (s := univ) fun y _ =>
    mul_le_mul_of_nonneg_left (rho_cap x k y) (rho_pos x j y)
  rwa [← Finset.sum_mul,rho_sum,one_mul] at he

end Flow

end Crystal
end Plaquette
