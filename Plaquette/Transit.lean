module

public import Plaquette.PhaseSquare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Diagonal charges on the two seams and exact translation of a bounded sine probe. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Surface
open Tensor Mirror
open scoped Kronecker


namespace Phase
variable {I : Type} [Fintype I]


def Quiet (r x : I → ℝ) := ∀ i, x i ≠ 0 → r i = 0

def Carries (r j : I → ℝ) (s : ℝ) (A : Sq I) :=
  ∀ i k, A i k ≠ 0 → (r i - r k)^2 = 1 ∧ j i - j k = s * (r i - r k)

def signed (r : I → ℝ) (A : Sq I) : Sq I :=
  Matrix.of fun i k => (r i - r k)*A i k

variable {r j x : I → ℝ} {s : ℝ} {A : Sq I}

omit [Fintype I] in
theorem Carries.tr (h : Carries r j s A) : Carries r j s Aᵀ := by
  intro i k ha
  have he := h k i ha
  constructor <;> linarith only [he.1,he.2]

omit [Fintype I] in
theorem Quiet.by_mul (h : Quiet r x) (f : I → ℝ) : Quiet r (f*x) :=
  fun i hi => h i (right_ne_zero_of_mul hi)

theorem Quiet.sign (h : Quiet r x) (A : Sq I) :
    signed r A *ᵥ x = r * (A *ᵥ x) := by
  funext i
  simp only [signed,Matrix.mulVec,dotProduct,Matrix.of_apply,Pi.mul_apply,Finset.mul_sum]
  refine sum_congr rfl fun k _ => ?_
  by_cases hk : x k = 0
  · rw [hk,mul_zero,mul_zero,mul_zero]
  · rw [h k hk,sub_zero,mul_assoc]

theorem Quiet.adjoint (h : Quiet r x) (A : Sq I) :
    (signed r A)ᵀ *ᵥ x = -(r * (Aᵀ *ᵥ x)) := by
  have he : (signed r A)ᵀ = -signed r Aᵀ := by
    ext i k
    change (r k - r i)*A k i = -((r i - r k)*A k i)
    ring
  rw [he,neg_mulVec,h.sign]

theorem Carries.unit (h : Carries r j s A) (hx : Quiet r x) :
    r * (r * (A *ᵥ x)) = A *ᵥ x := by
  funext i
  simp only [Matrix.mulVec,dotProduct,Pi.mul_apply,Finset.mul_sum]
  refine sum_congr rfl fun k _ => ?_
  by_cases hh : A i k * x k = 0
  · rw [hh,mul_zero,mul_zero]
  have he := (h i k (left_ne_zero_of_mul hh)).1
  rw [hx k (right_ne_zero_of_mul hh),sub_zero] at he
  rw [← mul_assoc,← sq,he,one_mul]

theorem Carries.mass (h : Carries r j s A) (hx : Quiet r x) :
    size (r * (A *ᵥ x)) = size (A *ᵥ x) := by
  rw [size,mul_dot,h.unit hx]; rfl

theorem Carries.pass (h : Carries r j 0 A) (f : ℝ → ℝ) (x : I → ℝ) :
    A *ᵥ ((f ∘ j)*x) = (f ∘ j)*(A *ᵥ x) := by
  funext i
  simp only [Matrix.mulVec,dotProduct,Pi.mul_apply,Function.comp_apply,Finset.mul_sum]
  refine sum_congr rfl fun k _ => ?_
  by_cases ha : A i k = 0
  · rw [ha,zero_mul,zero_mul,mul_zero]
  rw [sub_eq_zero.mp ((h i k ha).2.trans (zero_mul _))]
  ring

theorem translated (x r α : ℝ) (h : r^2 = 1) :
    Real.sin (α*(x+r)) = Real.cos α * Real.sin (α*x) +
      Real.sin α * (Real.cos (α*x) * r) := by
  have hh := sq_eq_one_iff.mp h
  rcases hh with rfl|rfl <;> simp only [mul_add,Real.sin_add,mul_one,
    mul_neg,Real.cos_neg,Real.sin_neg] <;> ring

theorem Carries.shift (h : Carries r j 1 A) (hx : Quiet r x) (α : ℝ) :
    A *ᵥ (sn α j * x) = Real.cos α • (sn α j * (A *ᵥ x)) -
      Real.sin α • (cs α j * (r * (A *ᵥ x))) := by
  funext i
  simp only [sn,cs,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct,
    Pi.mul_apply,Finset.mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  by_cases hh : A i k * x k = 0
  · rcases mul_eq_zero.mp hh with hh|hh <;> simp [hh]
  obtain ⟨hr,hj⟩ := h i k (left_ne_zero_of_mul hh)
  rw [hx k (right_ne_zero_of_mul hh),sub_zero] at hr hj
  rw [show j k = j i + -r i by linarith only [hj],
    translated _ _ _ (by rw [neg_sq];exact hr)]
  ring

end Phase

end Surface
end Plaquette
