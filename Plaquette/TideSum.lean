module

public import Plaquette.JadeNet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Reversible exponential price for the full angular correction. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Angular
open Filter Topology Harmonic Polymer Seed.Coat Coarse.Choices Veil
open scoped Classical ComplexConjugate
variable {n N M : ℕ} {a t : ℝ} {F H : Errors n} {A B S : Part n} {x y z : Site n}
  {j k : Current n} {e : Bond n} {θ : Bond n → ℝ}

variable {b : ℝ} {f : Part n → ℝ}

theorem Gentle.tide (h : Gentle n f) (A : Part n) :
    Real.exp (-(A.card:ℝ)) ≤ total f A ∧ total f A ≤ Real.exp A.card := by
  have hh := (h.safe A).2 ∅ (empty_subset _)
  rw [total_empty,h.1.unit,one_mul] at hh
  unfold paid Polymer.fee at hh
  simp [sum_const,nsmul_eq_mul] at hh
  constructor
  · rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    refine hh.trans ?_
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      unfold Seed.Coat.leak;linarith [Nat.cast_nonneg (α:=ℝ) A.card])) (h.safe A).1.le
  have he (B : Part n) : f B ≤ 1 := by
    refine (le_abs_self _).trans ((le_mul_of_one_le_right (abs_nonneg _)
      (one_le_pow₀ (show 1 ≤ limit B by
        rw [limit,prod_const];exact one_le_pow₀ (Real.one_le_exp zero_le_one)))).trans
      ((h.2 B).trans (pow_le_one₀ Seed.Coat.leak_pos.le (by norm_num [Seed.Coat.leak]))))
  refine (sum_le_sum fun B (_ : B ∈ A.powerset) => he B).trans ?_
  rw [sum_const,card_powerset,nsmul_eq_mul,mul_one,← mul_one (A.card:ℝ),Real.exp_nat_mul]
  push_cast
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _

end Angular
end Plaquette
