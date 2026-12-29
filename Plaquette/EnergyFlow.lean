module

public import Plaquette.River
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr

/-! Explicit Green diagonal estimate without a momentum integral or a box-size error. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Crystal
namespace Flow
set_option synthInstance.maxSize 4096


variable {d : ℕ}


variable {k : ℕ} (x : Cube d)

theorem coarse_print (hk : k ≤ d) :
    footprint d k ≤ 3 * ((2*(k:ℝ)+1)⁻¹)^2 := by
  have he := inv_anti₀ (size_pos d k) (size_mono (Nat.le_succ k))
  rw [size_of_le hk] at he
  rw [footprint,size_of_le hk]
  have hp := (size_pos d (k+1)).le
  have hh := mul_le_mul_of_nonneg_right he (show 0 ≤ (2*(k:ℝ)+1)⁻¹ by positivity)
  linarith only [hh,mul_self_le_mul_self (inv_nonneg.mpr hp) he]

theorem step_cost (hk : k ≤ d) (hp : 0 < k) :
    outlay d k ≤ 1/(8*(k:ℝ)) - 1/(8*((k:ℝ)+1)) := by
  refine le_trans (mul_le_mul_of_nonneg_left (coarse_print hk)
    (by positivity : 0 ≤ 2*((k:ℝ)+1)^2/(3*((2*k+1)*(2*k+3))))) ?_
  field_simp
  linarith [Nat.cast_nonneg (α := ℝ) k]

theorem two_steps (hd : 2 ≤ d) :
    work (river x 2) (river x 2) ≤ 0.22 := by
  have h1 : 1 ≤ d := by omega
  have he := river_more x h1 (by decide)
  have hh : outlay d 1 ≤ 0.22 - 44/243 := by
    norm_num [outlay,footprint,size_of_le h1,size_of_le hd]
  linarith only [he,hh,river_origin x h1]

theorem energy_to (hd : 2 ≤ d) (hk : k ≤ d+1) (h : 2 ≤ k) :
    work (river x k) (river x k) ≤ 0.22 + 1/16 - 1/(8*(k:ℝ)) := by
  induction k, h using Nat.le_induction with
  | base => simpa using (show work (river x 2) (river x 2) ≤
      (0.22:ℝ)+1/16-1/(8*2) from (two_steps x hd).trans (by norm_num))
  | succ k h ih =>
    have hk' : k ≤ d := by omega
    have hp : 0 < k := by omega
    rw [Nat.cast_succ]
    linarith only [ih (by omega),step_cost hk' hp,river_more x hk' hp]

theorem energy_end (hd : 2 ≤ d) :
    work (river x (d+1)) (river x (d+1)) ≤ 0.2825 := by
  have he := energy_to x hd (le_refl (d+1)) (by omega)
  linarith only [he,show 0 ≤ 1/(8*((d+1:ℕ):ℝ)) by positivity]

theorem work_scale (t : ℝ) (U V : Wire d) :
    work (t • U) V = t * work U V := by
  simp only [work,product,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

theorem price_potential (hd : 2 ≤ d) (f : Profile d) (t : ℝ) :
    0 ≤ dir f f + 2*t*(f x - expectation f) + 0.2825*t^2 := by
  have he := work_pos (t • river x (d+1) + gradient f)
  rw [work_next,work_scale,work_symm (river _ _) (t • _),work_scale,work_scale,
    river_charge,work_dir] at he
  linarith only [he,mul_le_mul_of_nonneg_right (energy_end x hd) (sq_nonneg t)]

end Flow

end Crystal
end Plaquette
