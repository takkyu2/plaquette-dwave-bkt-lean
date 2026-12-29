module

public import Plaquette.DawnProbe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Uniform positive and finite bounds for the Euclidean amplitude. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Alder
open scoped Classical
open Filter Topology Harmonic Horizon PairLimit Flux
variable {O I B Z : Type} [Fintype O] [DecidableEq O] [Fintype I] [Fintype B]
    {n D : ℕ} {K M p α t E β : ℝ} {x y : Site n} {i j : Z}
    {G : Cell O I B} {V : Z → Fin 4 → O}

open SpinWave Height
set_option synthInstance.maxSize 4096
variable {u v : SpinWave.Point} {κ : ℕ → ℝ} {φ : ℕ → ℕ}

open Height.Slate
variable {U W : ℕ → SpinWave.Point}

theorem compare_lengths (u v : SpinWave.Point) :
    (radius u v:ℝ) ≤ Slate.length u v ∧ Slate.length u v ≤ 2*(radius u v:ℝ) := by
  have ha (x y : ℤ) : ((x-y).natAbs:ℝ) = |(x:ℝ)-y| := by
    rw [← Int.cast_sub,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  rw [SpinWave.radius,Nat.cast_max,ha,ha]
  let x := (u.1:ℝ)-v.1
  let y := (u.2:ℝ)-v.2
  change max |x| |y| ≤ Real.sqrt (x^2+y^2) ∧ Real.sqrt (x^2+y^2) ≤ 2*max |x| |y|
  have he := Real.sq_sqrt (by positivity : 0 ≤ x^2+y^2)
  have hh := Real.sqrt_nonneg (x^2+y^2)
  rcases le_total |x| |y| with h|h
  · rw [max_eq_right h]
    have hl := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs,sq_abs] at hl
    constructor <;> nlinarith [sq_abs y,abs_nonneg y]
  rw [max_eq_left h]
  have hl := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,sq_abs] at hl
  constructor <;> nlinarith [sq_abs x,abs_nonneg x]

theorem length_pos (h : u ≠ v) : 0 < Slate.length u v :=
  lt_of_lt_of_le (by exact_mod_cast radius_pos h) (compare_lengths u v).1

theorem scale_eq (h : u ≠ v) : scale K u v = (Slate.length u v)^(SpinWave.eta K) :=
  (Real.rpow_def_of_pos (length_pos h) _).symm

def low (K : ℝ) := 1/512 * ((1:ℝ)/2)^(SpinWave.eta K)
def high (K : ℝ) := 1/3 * (2:ℝ)^(SpinWave.eta K)
theorem low_pos (K : ℝ) : 0 < low K := by unfold low; positivity

theorem compact_value (hK : 0 < K) (h : u ≠ v) {a : ℝ} (ha : Power K (radius u v) a) :
    scale K u v * a ∈ Set.Icc (low K) (high K) := by
  have hp : (1:ℝ) ≤ radius u v := by exact_mod_cast radius_pos h
  have hh := compare_lengths u v
  have hz : 0 < 1+(radius u v:ℝ) := by positivity
  have hl : 1/2 ≤ Slate.length u v/(1+(radius u v:ℝ)) := (le_div_iff₀ hz).mpr (by linarith [hh.1])
  have hu : Slate.length u v/(1+(radius u v:ℝ)) ≤ 2 := (div_le_iff₀ hz).mpr (by linarith [hh.2])
  have he (r : ℝ) : scale K u v * (r*(1+(radius u v:ℝ))^(-SpinWave.eta K)) =
      r * (Slate.length u v/(1+(radius u v:ℝ)))^(SpinWave.eta K) := by
    rw [scale_eq h,Real.rpow_neg hz.le,Real.div_rpow (length_pos h).le hz.le]
    ring
  have hs : 0 ≤ scale K u v := (Real.exp_pos _).le
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left ha.1 hs)
    rw [he]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by norm_num) hl (SpinWave.eta_pos hK).le) (by norm_num)
  refine le_trans (mul_le_mul_of_nonneg_left ha.2 hs) ?_
  rw [he]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ((by norm_num : (0:ℝ) ≤ 1/2).trans hl)
    hu (SpinWave.eta_pos hK).le) (by norm_num)

end Alder
end Plaquette
