module

public import Plaquette.LightCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The finite-size remainder in the spectral price, with an explicit lower cutoff on the period. -/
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

theorem small_log {x : ℝ} (hx : 10^24 ≤ x) :
    96*(1+Real.log x) ≤ 0.003*√x := by
  have hx' : 0 < x := by linarith only [hx]
  have he : 10^12 ≤ √x :=
    Real.le_sqrt (by norm_num) hx'.le |>.mpr (by linarith only [hx])
  have hf : 10^6 ≤ √(√x) :=
    Real.le_sqrt (by norm_num) (sqrt_nonneg _) |>.mpr (by linarith only [he])
  have hl := Real.log_le_sub_one_of_pos (show 0 < √(√x) by positivity)
  rw [Real.log_sqrt (by positivity),Real.log_sqrt hx'.le] at hl
  linarith only [hl,hf,Real.sq_sqrt (Real.sqrt_nonneg x),
    mul_le_mul_of_nonneg_left hf (Real.sqrt_nonneg (√x))]

theorem light_error (hd : 10^24 ≤ d) :
    4*u (2*(d/2)) * (24*Sheet.effort (d+1)) ≤ 0.003 := by
  have he : (10:ℝ)^24 ≤ ↑(d+1:ℕ)+1 := by
    push_cast
    linarith only [show (10:ℝ)^24 ≤ d by exact_mod_cast hd]
  have hu : (↑(d+1:ℕ)+1 : ℝ) ≤ 3*↑(2*(d/2):ℕ)+1 := by
    exact_mod_cast (show d+1+1 ≤ 3*(2*(d/2))+1 by omega)
  have hl := (small_log he).trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hu) (by norm_num))
  change 96 * Sheet.effort (d+1) ≤ _ at hl
  have h := Sheet.effort_one (d+1)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (u_sqrt (2*(d/2))) (show (0:ℝ) ≤ 4 by norm_num)) (by linarith only [h])).trans ?_
  field_simp
  linarith only [hl]

variable [NeZero n]
theorem price_bounds (hn : 2 ≤ n) (hu : n ≤ 3) (hd : 10^24 ≤ d) :
    (∑ k : Grid n d, plus (speed k)) ≤ 1.212*vol n d ∧
    (∑ k : Grid n d, minus (speed k)) ≤ 0.450*vol n d := by
  refine ⟨plus_total speed speed_bound speed_neg (m:=d/2)
    (fun j hj => even_walk hn hu (by omega)) ?_,
    minus_total speed speed_bound speed_neg (speed_second (by omega) hu)⟩
  have hc := (temp_bound hn hu (show 2 ≤ d by omega)).trans
    (mul_le_mul_of_nonneg_left (temp_high n d) (vol_pos n d).le)
  refine (mul_le_mul_of_nonneg_left hc (mul_nonneg (by norm_num) (u_pos _).le)).trans ?_
  change _ ≤ 0.003*vol n d
  linarith only [mul_le_mul_of_nonneg_right (light_error hd) (vol_pos n d).le]


end Light
end Crystal
end Plaquette
