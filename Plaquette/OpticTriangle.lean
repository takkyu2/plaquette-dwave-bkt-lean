module

public import Plaquette.TriangleTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Uniform finite geometric quadrature on all excitation energies at least .02. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open Matrix Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
namespace Optic
open Real
set_option synthInstance.maxSize 4096

variable {δ x : ℝ} {m : ℕ}
def triangle (m : ℕ) (δ : ℝ) (f : ℝ → ℝ) :=
  δ * Surface.sumsOver m (fun j i => f (δ*((j:ℝ)-i))) / m

def coeff (δ x : ℝ) := Real.exp (-(δ*x)) / (1-Real.exp (-(δ*x)))

theorem coeff_bound (h : 0 < δ*x) : 0 ≤ coeff δ x ∧
    δ*x * coeff δ x ≤ 1 ∧ 1 ≤ δ*x*(1+coeff δ x) := by
  have he : 0 < 1-Real.exp (-(δ*x)) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  refine ⟨div_nonneg (exp_pos _).le he.le,?_,?_⟩
  · rw [coeff,← mul_div_assoc,div_le_iff₀ he]
    have hh := mul_le_mul_of_nonneg_right (add_one_le_exp (δ*x)) (exp_pos (-(δ*x))).le
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at hh
    linarith only [hh]
  rw [coeff,mul_add,← mul_div_assoc,← sub_le_iff_le_add',le_div_iff₀ he]
  linarith only [add_one_le_exp (-(δ*x))]

theorem triangle_eq (hm : 0 < m) (h : 0 < δ*x) :
    triangle m δ (fun t => Real.exp (-t*x)) =
    δ*coeff δ x - (δ/m)*coeff δ x*(1+coeff δ x)*(1-Real.exp (-(δ*x))^m) := by
  have he : 0 < 1-Real.exp (-(δ*x)) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  rw [triangle,show (fun j i : ℕ => Real.exp (-(δ*((j:ℝ)-i))*x)) =
      Surface.meshDecay (-(δ*x)) by funext j i; rw [Surface.meshDecay];congr 1;ring]
  have ht := Surface.mesh_triangle (-(δ*x)) m
  rw [coeff]
  field_simp
  linear_combination δ * ht

theorem triangle_bounds (hm : 0 < m) (hp : 0 < δ) (hx : 0.02 ≤ x)
    (hs : δ ≤ 1/10^16) (hg : 10^16 ≤ m*δ) :
    |triangle m δ (fun t => Real.exp (-t*x)) - 1/x| ≤ 1/10^11 := by
  have hx' : 0 < x := by linarith only [hx]
  have h := mul_pos hp hx'
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  rw [triangle_eq hm h]
  obtain ⟨ha,hb,hc⟩ := coeff_bound h
  have hd : 0 ≤ 1-Real.exp (-(δ*x))^m := sub_nonneg.mpr (pow_le_one₀ (exp_pos _).le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr h.le)))
  have h1 : δ*coeff δ x ≤ 1/x := (le_div_iff₀ hx').mpr (by linarith only [hb])
  have h2 : 1/x ≤ δ + δ*coeff δ x := (div_le_iff₀ hx').mpr (by linarith only [hc])
  have hc1 : δ * coeff δ x ≤ 50 :=
    h1.trans ((div_le_iff₀ hx').mpr (by linarith only [hx]))
  have hc2 : (1+coeff δ x)/m ≤ 1/10^14 := by
    rw [div_le_iff₀ hm']
    apply le_of_mul_le_mul_left _ hp
    linarith only [hc1,hg,hs]
  have he : δ/m * coeff δ x * (1+coeff δ x) * (1-Real.exp (-(δ*x))^m) ≤ 50/10^14 := by
    refine (mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))).trans ?_
    rw [show δ/m*coeff δ x*(1+coeff δ x) = (δ*coeff δ x)*((1+coeff δ x)/m) by ring]
    exact (mul_le_mul hc1 hc2 (by positivity) (by norm_num)).trans (by norm_num)
  have hv : 0 ≤ δ/m*coeff δ x*(1+coeff δ x)*(1-Real.exp (-(δ*x))^m) := by positivity
  rw [abs_le]
  constructor <;> linarith only [hv,h1,h2,he,hs]

end Optic
end Mol
end Plaquette
