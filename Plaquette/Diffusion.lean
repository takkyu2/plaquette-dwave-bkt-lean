module

public import Plaquette.LazyWalk
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr

/-! Finite walk comparison to control the negative part of the inverse Laplacian. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Crystal
namespace Flow
set_option synthInstance.maxSize 4096


variable {d : ℕ}


variable {f : Profile d}

def smooth (f : Profile d) : ℕ → Profile d
  | 0 => f
  | n+1 => relax (smooth f n)

theorem smooth_mean (hz : ∑ y, f y = 0) (n : ℕ) :
    ∑ y, smooth f n y = 0 := by
  induction n with
  | zero => exact hz
  | succ n ih => exact relax_zero ih

theorem smooth_price (hz : ∑ y, f y = 0) (n : ℕ) :
    dir (smooth f n) (smooth f n) ≤ Real.exp (n*(-speed d)) * dir f f := by
  induction n with
  | zero => simp [smooth]
  | succ n ih =>
    exact (relax_decay (smooth_mean hz n)).trans
      ((mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le).trans_eq (by
        rw [← mul_assoc,← Real.exp_add,Nat.cast_succ,add_mul,one_mul,add_comm]))

theorem smooth_floor {m : ℝ} (hh : ∀ i, m ≤ lap f i) (n : ℕ) (y : Cube d) :
    m ≤ lap (smooth f n) y := by
  induction n generalizing y with
  | zero => exact hh _
  | succ n ih => rw [smooth,lap_relax]; exact relax_floor ih _

theorem smooth_value {m : ℝ} (hh : ∀ i, m ≤ lap f i) (n : ℕ) (y : Cube d) :
    smooth f n y ≤ f y - n*m/12 := by
  induction n with
  | zero => simp [smooth]
  | succ n ih =>
    rw [smooth,relax,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Nat.cast_succ]
    linarith only [ih,smooth_floor hh n y]

def horizon (d : ℕ) := 45 * (2*(d+1))^2

theorem horizon_eq (d : ℕ) : (horizon d : ℝ) = 45 * length d ^ 2 := by
  simp [length,horizon]

theorem decay_factor (d : ℕ) :
    Real.exp (horizon d*(-speed d)) ≤ 1/20000 := by
  have hp := length_pos d
  rw [horizon_eq,speed,show 45*length d^2 * -(2/(9*length d^2)) = -10 by field_simp; ring,
    Real.exp_neg,← one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  rw [show (10:ℝ) = (10:ℕ)*(1:ℝ) by norm_num,Real.exp_nat_mul]
  exact le_trans (show (20000:ℝ) ≤ 2.7^10 by norm_num)
    (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _)

theorem smooth_min (hd : 2 ≤ d) (hz : ∑ y, f y = 0)
    (he : dir f f ≤ 0.2825) (y : Cube d) :
    -0.002 ≤ smooth f (horizon d) y := by
  have hx := (smooth_price hz (horizon d)).trans
    (mul_le_mul (decay_factor d) he (dir_nonneg _) (by norm_num))
  have hh := price_potential y hd (smooth f (horizon d)) 0.007
  rw [expectation,smooth_mean hz,zero_div] at hh
  linarith only [hx,hh]

theorem heat_floor (hd : 128 ≤ d) (hz : ∑ y, f y = 0)
    (he : dir f f ≤ 0.2825) (hh : ∀ i, -1/total d ≤ lap f i) (y : Cube d) :
    -0.017 ≤ f y := by
  have hp : 258 ≤ length d := by
    have hv : (128:ℝ) ≤ d := by exact_mod_cast hd
    unfold length; linarith
  have hs : 0 < length d := by linarith
  have hv := (smooth_min (by omega) hz he y).trans (smooth_value hh (horizon d) y)
  have ht : (horizon d:ℝ) * (-1/total d) / 12 = -(15/(4*length d)) := by
    rw [horizon_eq,count_cube]; field_simp; ring
  rw [ht] at hv
  have hl : 15/(4*length d) ≤ 0.015 := by rw [div_le_iff₀ (by positivity)]; linarith
  linarith

end Flow

end Crystal
end Plaquette
