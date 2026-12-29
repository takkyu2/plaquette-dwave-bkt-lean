module

public import Plaquette.JadeProject
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The real three-point inequality is a sum of two squares. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Angular
open Filter Topology Harmonic Polymer Seed.Coat Coarse.Choices Veil
open scoped Classical ComplexConjugate
variable {n N M : ℕ} {a t : ℝ} {F H : Errors n} {A B S : Part n} {x y z : Site n}
  {j k : Current n} {e : Bond n} {θ : Bond n → ℝ}

theorem cos_triangle (u v : ℝ) :
    0 ≤ Real.cos (u-v) - 2*Real.cos u - 2*Real.cos v + 3 := by
  rw [Real.cos_sub]
  nlinarith [sq_nonneg (Real.cos u + Real.cos v - 2),
    sq_nonneg (Real.sin u + Real.sin v),Real.sin_sq_add_cos_sq u,Real.sin_sq_add_cos_sq v]

theorem display_re {f : Field n}
    (ht : polynomial F (color f) N univ = ↑t) (x y : Site n) :
    (display F N x y f).re = Real.cos (2*(f y-f x))*t := by
  rw [display,ht,Complex.mul_re]
  simp [amplitude,Complex.exp_re]

theorem real_test (h : ∀ θ, ∃ t : ℝ, 0 < t ∧ polynomial F θ N univ = ↑t)
    (x y z : Site n) (f : Field n) :
    0 ≤ ((display F N x y - (2:ℂ) • display F N x z -
      (2:ℂ) • display F N y z + (3:ℂ) • display F N x x) f).re := by
  obtain ⟨t,hp,ht⟩ := h (color f)
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Complex.add_re,
    Complex.sub_re,← Complex.ofReal_ofNat,Complex.re_ofReal_mul,display_re ht,sub_self,mul_zero,Real.cos_zero,one_mul]
  have hh := cos_triangle (2*(f z-f x)) (2*(f z-f y))
  rw [show 2*(f z-f x)-2*(f z-f y) = 2*(f y-f x) by ring] at hh
  linarith only [mul_nonneg hh hp.le]

end Angular
end Plaquette
