module

public import Plaquette.MolMixing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Removing self pairs exactly recovers the completed two-orientation spin exponent. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Tensor Matrix

namespace Cellar
open Crown
open Crown.Twins (Mix oven oven_sym)
variable {J : Type} [Fintype J] [DecidableEq J]


open Intra
variable (J) [Nonempty J]

omit [DecidableEq J] in
theorem slope_eq (t : ℝ) (q : Mix) (γ : ℝ) :
    (population J - 1)*slope J t q γ = population J * (t*(1+q.v)*γ) := by
  rw [slope,mul_div_cancel₀ _ (by linarith [population_min J])]

omit [DecidableEq J] in
theorem cost_eq (t : ℝ) (q : Mix) (γ : ℝ) :
    (population J - 1)*shiftCost J t q γ = selfTerm t q - population J * (t*(1+q.v)*γ^2) := by
  rw [shiftCost,mul_div_cancel₀ _ (by linarith [population_min J])]

theorem double_turn (t : ℝ) (q : Mix) (γ : ℝ) :
    let Y := ∑ e : Edge J, turn (left e) (right e) t q γ
    Y + Y = (2*population J) • oven J t q γ := by
  have h := twice_sum (fun i j : Tag J => turn i j t q γ) (fun i j => turn_comm i j t q γ)
  dsimp only at h ⊢
  rw [eq_sub_iff_add_eq.mpr h]
  simp only [turn,bare_self,sum_add_distrib,← smul_sum,sum_const_tag]
  rw [bare_oven J t q γ]
  have h₁ (X : Double J) :
      (population J * slope J t q γ) • X =
      slope J t q γ • X + (population J * (t*(1+q.v)*γ)) • X := by
    rw [← slope_eq,sub_mul,one_mul,sub_smul,add_sub_cancel]
  have h₂ (X : Double J) :
      (population J * shiftCost J t q γ) • X =
      shiftCost J t q γ • X + (selfTerm t q - population J * (t*(1+q.v)*γ^2)) • X := by
    rw [← cost_eq,sub_mul,one_mul,sub_smul,add_sub_cancel]
  have c := h₁ (∑ i : Tag J, tag i axial)
  have d := h₂ (1:Double J)
  rw [population] at c d ⊢
  have z₁ := sub_eq_zero.mpr c
  have z₂ := sub_eq_zero.mpr d
  conv_rhs => rw [← add_zero ((2 * (2 * pop J)) • oven J t q γ),
    ← show (2:ℝ) • (0:Double J) = 0 by rw [smul_zero],← z₁]
  conv_rhs => rw [← add_zero (_ + _),← show (2*pop J) • (0:Double J) = 0 by rw [smul_zero],← z₂]
  module

theorem turn_total (t : ℝ) (q : Mix) (γ : ℝ) :
    (population J)⁻¹ • (∑ e : Edge J, turn (left e) (right e) t q γ) = oven J t q γ := by
  have h := congrArg ((1/2:ℝ) • ·) (double_turn J t q γ)
  have hj : population J ≠ 0 := by linarith [population_min J]
  rw [← two_smul ℝ,smul_smul,smul_smul,show (1/2:ℝ)*2 = 1 by norm_num,one_smul,
    show (1/2:ℝ)*(2*population J) = population J by ring] at h
  rw [h,inv_smul_smul₀ hj]

end Cellar

end Mol
end Plaquette
