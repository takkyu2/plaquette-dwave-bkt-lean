module

public import Plaquette.ToneDisk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

/-! Uniform control of finite-ring image terms by an inverse-square summable weight. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Height
namespace Diagonal
open Matrix Real Filter Topology
open scoped ComplexConjugate
set_option synthInstance.maxSize 4096
variable {n : ℕ}


theorem bernoulli (s : ℝ) (hs : 0 ≤ s) (k : ℕ) :
    1 + k*s + k*((k:ℝ)-1)/2*s^2 ≤ (1+s)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : 0 ≤ (k:ℝ) * ((k:ℝ)-1) := by
      by_cases hk : k = 0
      · simp [hk]
      exact mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk))
    rw [pow_succ,Nat.cast_succ]
    exact le_trans (by linarith only [mul_nonneg h (show 0 ≤ s^3 by positivity)])
      (mul_le_mul_of_nonneg_right ih (show 0 ≤ 1+s by positivity))

theorem seed_rad {r : Coord n} (hr : r ≠ 0) :
    ‖seed (ang r)‖^side n * (1+(rad r:ℝ)^2) ≤ 1 := by
  have hs := sin_low hr
  have hl : (2:ℝ) ≤ side n := by exact_mod_cast (show 2 ≤ side n by unfold side;omega)
  have h : 1+(rad r:ℝ)^2 ≤ (1+sin (ang r)) ^ side n := by
    refine le_trans ?_ (bernoulli _ hs.le _)
    have hv := pow_le_pow_left₀ (by positivity) (sin_rad hr) 2
    linarith only [hv,mul_nonneg (show 0 ≤ (side n:ℝ) by positivity) hs.le,
      mul_nonneg (mul_nonneg (show 0 ≤ (side n:ℝ) by positivity) (sub_nonneg.mpr hl))
        (sq_nonneg (sin (ang r)))]
  refine le_trans (mul_le_mul_of_nonneg_left h (by positivity)) ?_
  rw [← mul_pow]
  exact pow_le_one₀ (by positivity) (seed_norm hs)

theorem disk_err {r : Coord n} (hr : r ≠ 0) :
    |∑ p : Coord n, ((disk (seed (ang r)*e p)).re - 1)| * (rad r:ℝ)^2 ≤
    2 * side n := by
  let t := ‖seed (ang r)‖^side n
  have ht : 0 ≤ t := by unfold t;positivity
  have h₁ : t * (1+(rad r:ℝ)^2) ≤ 1 := seed_rad hr
  have h₂ := bound_disk _ (seed_lt (sin_low hr)) n
  rcases ht.eq_or_lt with h|h
  · rw [show ‖seed (ang r)‖^side n = 0 from h.symm] at h₂
    simp only [sub_zero,mul_one,mul_zero] at h₂
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg h₂ (sq_nonneg _)) (by positivity)
  apply le_of_mul_le_mul_right _ h
  rw [mul_assoc]
  exact le_trans (mul_le_mul_of_nonneg_left
    (show (rad r:ℝ)^2*t ≤ 1-t by linarith only [h₁]) (abs_nonneg _)) h₂

end Diagonal
end Height
end Plaquette
