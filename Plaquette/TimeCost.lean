module

public import Plaquette.TwoPoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Time separation is controlled by the energy-weighted sum rule.
Positivity follows directly from the ordered Boltzmann factors. -/
@[expose] public section
noncomputable section
open Matrix Finset NormedSpace
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


variable {κ : Type} [Fintype κ] [DecidableEq κ]

namespace Time


variable {H : Sq κ} (h : H.IsSymm) {A B : Sq κ}

theorem energy_comm (A : Sq κ) (i j : κ) :
    fourier h (lie H A) i j = (level h i - level h j)*fourier h A i j := by
  rw [lie,fourier_sub,fourier_mul,fourier_mul,fourier_base,Matrix.sub_apply,diagonal_mul,mul_diagonal]
  ring

theorem mode_sym (ha : Aᵀ = A) (i j : κ) :
    fourier h A j i = fourier h A i j := by
  change (fourier h A)ᵀ i j = _
  rw [← fourier_transpose,ha]

theorem energy_mode (ha : Aᵀ = A) (i : κ) :
    fourier h (double H A) i i =
      ∑ j, 2 * (level h j-level h i) * fourier h A i j ^ 2 := by
  rw [double,lie,fourier_sub,fourier_mul,fourier_mul,Matrix.sub_apply,Matrix.mul_apply,
    Matrix.mul_apply,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [energy_comm,energy_comm,mode_sym h ha i j]
  ring

def coeff (β t x y : ℝ) := Real.exp (-(β-t)*x) * Real.exp (-t*y)

theorem diagonal_weight (β t x : ℝ) : coeff β t x x = Real.exp (-β*x) := by
  rw [coeff,← Real.exp_add]
  congr 1; ring

theorem scalar_decay (β t x y : ℝ) :
    Real.exp (-β*x) - coeff β t x y ≤ t/2 * (Real.exp (-β*x) * (2*(y-x))) := by
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t*(x-y))) (Real.exp_pos (-β*x)).le
  rw [← Real.exp_add,show -β*x+t*(x-y) = -(β-t)*x+ -t*y by ring,Real.exp_add] at he
  unfold coeff
  linarith only [he]

theorem coeff_decay {β t : ℝ} (ht : 0 ≤ t) (hb : t ≤ β) (x y : ℝ) :
    coeff β t x y + coeff β t y x ≤ coeff β t x x + coeff β t y y := by
  have hm {a b : ℝ} (h : a ≤ b) :
      0 ≤ (Real.exp (-(β-t)*a)-Real.exp (-(β-t)*b)) *
      (Real.exp (-t*a)-Real.exp (-t*b)) :=
    mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left h (by linarith only [hb]))))
      (sub_nonneg.mpr (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr ht))))
  unfold coeff
  rcases le_total x y with h|h <;> linarith only [hm h]

variable [Nonempty κ] {β t : ℝ}
include h

theorem loss (ha : Aᵀ = A) (β t : ℝ) :
    state H β (A*A) - pair H β t A A ≤ t/2 * state H β (double H A) := by
  rw [state_modes h,pair_modes h,state_modes h,fourier_mul,← sub_div,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (positive h β).le
  simp only [energy_mode h ha,Matrix.mul_apply,Finset.mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [mode_sym h ha i j]
  have he := mul_le_mul_of_nonneg_right (scalar_decay β t (level h i) (level h j))
    (sq_nonneg (fourier h A i j))
  unfold coeff at he
  linarith only [he]

theorem time_upper (ht : 0 ≤ t) (hb : t ≤ β) (ha : Aᵀ = A) :
    pair H β t A A ≤ state H β (A*A) := by
  let f (t : ℝ) (i j : κ) := coeff β t (level h i) (level h j) * fourier h A i j *
    fourier h A j i
  have he (i j : κ) : f t i j + f t j i ≤ f 0 i j + f 0 j i := by
    have hh := mul_le_mul_of_nonneg_right (coeff_decay ht hb (level h i) (level h j))
      (sq_nonneg (fourier h A i j))
    rw [diagonal_weight,diagonal_weight] at hh
    simp only [f,coeff,sub_zero,neg_zero,zero_mul,Real.exp_zero,mul_one,mode_sym h ha i j]
    unfold coeff at hh
    linarith only [hh]
  have hh := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => he i j
  have sw (u : ℝ) : (∑ i, ∑ j, f u j i) = ∑ i, ∑ j, f u i j := sum_comm
  simp only [sum_add_distrib,sw t,sw 0] at hh
  rw [← pair_zero,pair_modes h,pair_modes h]
  apply div_le_div_of_nonneg_right _ (positive h β).le
  exact (show (∑ i, ∑ j, f t i j) ≤ ∑ i, ∑ j, f 0 i j by linarith only [hh])

theorem positive_double (hb : 0 < β) (ha : Aᵀ = A) :
    0 ≤ state H β (double H A) := by
  apply nonneg_of_mul_nonneg_right _ (by positivity : (0:ℝ) < β/2)
  exact (sub_nonneg.mpr (time_upper h hb.le le_rfl ha)).trans (loss h ha β β)

theorem time_lower (ha : Aᵀ = A) (β t : ℝ) : 0 ≤ pair H β t A A := by
  rw [pair_modes h]
  apply div_nonneg _ (positive h β).le
  refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
  rw [mode_sym h ha i j,mul_assoc _ (fourier h A i j)]
  exact mul_nonneg (by positivity) (mul_self_nonneg _)

end Time

end Lattice
end Plaquette
