module

public import Plaquette.CountPenalty
public import Plaquette.Tangent
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A charged Gibbs comparison gives entropy below 0.694 per square in the original state. -/
@[expose] public section
noncomputable section
open Matrix Finset NormedSpace
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


variable {κ : Type} [Fintype κ] [DecidableEq κ]

theorem cost_two : 2+254*Real.exp (-20) ≤ Real.exp 0.6939 := by
  have h : 2.718 ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have he : Real.exp (-20) ≤ 1/100000000 := by
    rw [Real.exp_neg,← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    rw [show (20:ℝ) = (20:ℕ)*(1:ℝ) by norm_num,Real.exp_nat_mul]
    exact le_trans (show (100000000:ℝ) ≤ 2.718^20 by norm_num)
      (pow_le_pow_left₀ (by norm_num) h _)
  refine le_trans (show 2+254*Real.exp (-20) ≤ 2.00001 by linarith only [he]) ?_
  apply le_of_pow_le_pow_left₀ (n := 10) (by decide) (Real.exp_pos _).le
  rw [← Real.exp_nat_mul,show (10:ℕ)*(0.6939:ℝ) = (7:ℕ)*1 + (-0.061:ℝ) by norm_num,
    Real.exp_add,Real.exp_nat_mul]
  exact le_trans (show (2.00001:ℝ)^10 ≤ 2.718^7 * 0.939 by norm_num)
    (mul_le_mul (pow_le_pow_left₀ (by norm_num) h _) (by
      linarith only [Real.add_one_le_exp (-0.061)]) (by norm_num) (by positivity))

theorem weighted_trial [Nonempty κ] {K H : Sq κ} (hk : K.IsSymm) (hh : H.IsSymm)
    {μ : Sq κ →ₗ[ℝ] ℝ} (hm : Law μ) {c : ℝ} (hc : (exp H).trace ≤ Real.exp c) :
    μ K ≤ Gibbs.avg K (K-H) + c := by
  rw [← Real.exp_le_exp,Real.exp_add]
  exact (score_cap hk hm).trans ((Gibbs.endpoint hk hh (le_refl _)).trans
    (mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le))


namespace Net
variable {κ I E : Type} [Fintype κ] [DecidableEq κ] [DecidableEq I]
    [Fintype I] [DecidableEq E] [Fintype E] (G : Net κ I E)


variable [Nonempty κ] {g β : ℝ}

omit [DecidableEq E] [Nonempty κ] in
theorem penalty {t : ℝ} (ht : 0 ≤ t)
    (hc : G.Cold (G.avg g β) (200000*g)) :
    G.avg g β (t • G.excitations univ) ≤
      t * (Fintype.card I * (200000*g)^2) := by
  rw [map_smul,smul_eq_mul,excitations,map_sum]
  refine mul_le_mul_of_nonneg_left ((sum_le_sum fun i _ => hc i).trans_eq ?_) ht
  rw [sum_const,nsmul_eq_mul,card_univ]

omit [DecidableEq E] in
theorem better_trial (hκ : (Fintype.card κ:ℝ) = 256^(Fintype.card I))
    {μ : Sq κ →ₗ[ℝ] ℝ} (hm : Law μ) (hg : 0 ≤ g) (hi : g ≤ 10^(-18:ℤ))
    (hc : G.Cold (G.avg g β) (200000*g)) :
    β * G.avg g β (G.ham g) ≤ β * μ (G.ham g) + 0.694 * Fintype.card I := by
  have hh : (Time.heat (G.excitations univ) 20).trace ≤ Real.exp (0.6939 * Fintype.card I) := by
    rw [G.count_bound hκ,mul_comm 0.6939,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) cost_two _
  have he := weighted_trial ((G.ham_sym g).smul (-β))
    ((G.excitations_tr univ).smul (-(20:ℝ))) hm hh
  change μ ((-β) • G.ham g) ≤ G.avg g β _ + _ at he
  rw [neg_smul (20:ℝ),sub_neg_eq_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at he
  norm_num at hi
  have ht : 20 * (200000*g)^2 ≤ 0.0001 := by linarith only [pow_le_pow_left₀ hg hi 2]
  linarith only [he,G.penalty (by norm_num : (0:ℝ) ≤ 20) hc,
    mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (Fintype.card I:ℝ))]

end Net
end Lattice
end Plaquette
