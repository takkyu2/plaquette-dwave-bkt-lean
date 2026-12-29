module

public import Plaquette.ThetaSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! One coordinate, with both a real translation and a unitary character. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Jacobi
open Tensor

open Complex
def constant (a : ℝ) := 1 / a ^ (1/2:ℝ)

def hot (a x y : ℝ) (k : ℤ) := piece (a*((k:ℝ)+x)^2) (((k:ℝ)+x)*y)
def cold (a x y : ℝ) (m : ℤ) := piece (((m:ℝ)-y)^2/a) ((m:ℝ)*x)

theorem hot_factor (a x y : ℝ) (k : ℤ) : hot a x y k =
    piece (a*x^2) (x*y) * Complex.exp
      (-Real.pi*(a:ℂ)*(k:ℂ)^2 + 2*Real.pi*(-(a:ℂ)*x+Complex.I*y)*k) := by
  unfold hot piece
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem cold_factor {a : ℝ} (ha : 0 < a) (x y : ℝ) (m : ℤ) : cold a x y m =
    piece (a*x^2) (x*y) * Complex.exp
      (-Real.pi/(a:ℂ)*((m:ℂ)+Complex.I*(-(a:ℂ)*x+Complex.I*y))^2) := by
  unfold cold piece
  rw [← Complex.exp_add]
  congr 1
  push_cast
  have h : (a:ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  rw [mul_add I,← mul_assoc I I,I_mul_I]
  field_simp
  ring_nf
  rw [I_sq]
  ring

theorem normalizer {a : ℝ} (ha : 0 < a) : 0 < constant a :=
  one_div_pos.mpr (Real.rpow_pos_of_pos ha _)

theorem scalar {a : ℝ} (ha : 0 < a) (x y : ℝ) :
    ∑' k, hot a x y k = (constant a:ℂ) * ∑' m, cold a x y m := by
  have h := Complex.tsum_exp_neg_quadratic (a:=(a:ℂ)) (by simpa using ha)
    (-(a:ℂ)*x+I*y)
  simp_rw [hot_factor,cold_factor ha]
  rw [tsum_mul_left,tsum_mul_left,h,constant,Complex.ofReal_div,Complex.ofReal_one,
    Complex.ofReal_cpow ha.le,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
  ring

theorem scalar_sum {a : ℝ} (ha : 0 < a) (x : ℝ) :
    Summable fun m : ℤ => Real.exp (-Real.pi*((m-x)^2/a)) := by
  let r := Real.pi/a
  have hr : 0 < r := div_pos Real.pi_pos ha
  have hs := (Harmonic.sum_shell (s:=1) (by norm_num)).summable
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) ?_
    (hs.mul_left (Real.exp (|-x|+1/r)))
  intro m
  rw [← Real.exp_add,Real.exp_le_exp]
  rw [show -Real.pi * (((m:ℝ)-x)^2/a) = -r*((m:ℝ)+ -x)^2 by unfold r; ring]
  exact scalar_loss hr _ _

end Jacobi
end Plaquette
