module

public import Plaquette.ToneAngle
public import Plaquette.ToneGreen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

/-! Each diagonal increment is a sine moment of the sampled Poisson kernels. -/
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


theorem spin_sq (z w : ℝ) :
    Complex.normSq (1-spin z w) = 1 + w^2 - 2*w*cos z := by
  have h : Complex.normSq (spin z w) = w^2 := by
    rw [← Complex.sq_norm,spin_norm,sq_abs]
  rw [Complex.normSq_apply,spin_re] at h
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re,
    Complex.one_im,spin_re]
  linarith only [h]

theorem disk_eval (z y : ℝ) (hz : 0 < sin z) :
    (disk (spin y (coeff z))).re = sin z / (1 - cos z * cos y) := by
  have h : 0 < 1+sin z := by positivity
  have hsq : 1 + coeff z ^ 2 = 2/(1+sin z) := by
    unfold coeff
    field_simp
    linarith only [sin_sq_add_cos_sq z]
  have he : 0 < 1-cos z*cos y := by
    have h₁ : |cos z| < 1 := by
      nlinarith only [sq_abs (cos z),sin_sq_add_cos_sq z,sq_pos_of_pos hz]
    have ht : |cos z*cos y| < 1 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (abs_cos_le_one y) (abs_nonneg _)).trans_lt (by simpa)
    exact sub_pos.mpr (lt_of_le_of_lt (le_abs_self _) ht)
  have hf : Complex.normSq (1-spin y (coeff z)) = 2*(1-cos z*cos y)/(1+sin z) := by
    rw [spin_sq,hsq,coeff]
    ring

  rw [disk,two_mul,Complex.sub_re,Complex.add_re,Complex.inv_re,hf,Complex.sub_re,
      Complex.one_re,spin_re,coeff]
  field_simp
  ring

theorem cos_pair (z w : ℝ) :
    cos (2*w) + cos (2*z-2*w) = 2*cos z*cos (2*w-z) := by
  rw [two_mul (cos z),add_mul]
  have he := cos_add z (2*w-z)
  have hf := cos_sub z (2*w-z)
  rw [show z+(2*w-z) = 2*w by ring] at he
  rw [show z-(2*w-z) = 2*z-2*w by ring] at hf
  linarith

theorem diff_cos (k z : ℝ) :
    cos (2*k*z) - cos (2*(k+1)*z) = 2*sin ((2*k+1)*z) * sin z := by
  have he := cos_add ((2*k+1)*z) z
  have hf := cos_sub ((2*k+1)*z) z
  rw [show (2*k+1)*z+z = 2*(k+1)*z by ring] at he
  rw [show (2*k+1)*z-z = 2*k*z by ring] at hf
  linarith

def tone (k : ℕ) (r : Coord n) := sin ((2*k+1)*ang r)

theorem term_diff (k : ℕ) (r p : Coord n) (hr : r ≠ 0) :
    term (k+1) r p - term k r p = tone k r * (disk (seed (ang r)*e p)).re := by
  rw [term,term,← sub_div,C_mul,C_mul,Nat.cast_succ,C_sub,C_eq,C_eq,S_eq,S_eq,
    ← cos_sub,sub_sub_sub_cancel_left,← sub_add_eq_sub_sub,cos_pair,diff_cos,
    seed_char,disk_eval _ _ (sin_low hr),tone]
  rw [show 2 - 2*cos (ang r)*cos (2*ang p-ang r) =
    2*(1-cos (ang r)*cos (2*ang p-ang r)) by ring,mul_assoc,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0),mul_div_assoc]

end Diagonal
end Height
end Plaquette
