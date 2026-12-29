module

public import Plaquette.CableCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Exponential decay of the marked electronic coefficients gives exactly the starting budget, even with the extra electron Fourier weight. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Cable
open Beads Harmonic Veil Filter Topology Seed.Coat Coarse.Choices
variable {n N m : ℕ} {a b x ε δ K : ℝ} {j k : ℤ}
  {F H : Errors n} {A B D : Part n} {u v : Current n}

def toll (ε : ℝ) (j : ℤ) := ε * Real.exp (-2*|(j:ℝ)|)

theorem toll_nn (he : 0 ≤ ε) (j : ℤ) : 0 ≤ toll ε j := mul_nonneg he (Real.exp_pos _).le

theorem toll_le (he : 0 ≤ ε) (hh : ε ≤ 1) (j : ℤ) : toll ε j ≤ 1 :=
  (mul_le_of_le_one_right he (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (abs_nonneg _)))).trans hh

theorem rate_le (ha : Big a) : rate a ≤ 1 := by
  have ht := ha.one
  unfold rate Seed.Circuit.decay Theta.rate Theta.low
  field_simp
  nlinarith

theorem shell_le (ha : Big a) (he : 0 ≤ ε) (N : ℕ) :
    ∑ j ∈ Theta.band N, 3 * toll ε j * Theta.toll (rate a) j ≤ (3*ε) * fee 1 := by
  have h := (sum_shell (s:=1) zero_lt_one).mul_left (3*ε)
  refine le_trans (sum_le_sum fun j _ => ?_) (h.summable.sum_le_tsum (Theta.band N)
    (fun _ _ => by positivity) |>.trans_eq h.tsum_eq)
  simp only [toll,Theta.toll,← mul_assoc]
  rw [mul_assoc (3*ε),← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by nlinarith [rate_le ha,abs_nonneg (j:ℝ)])) (by positivity)

theorem budget (ha : Big a) (he : 0 ≤ ε) (hc : (3*ε)*fee 1 ≤ small a)
    (hF : ∀ (A : Part n) (u : Current n), |F A u| ≤ ∏ e ∈ A, 3 * toll ε (u e)) :
    Seed.Coat.budget a F := by
  intro A N
  refine le_trans (b:=∑ u ∈ box A N, ∏ e ∈ A, 3*toll ε (u e)*Theta.toll (rate a) (u e))
    (sum_le_sum fun u _ => ?_) ?_
  · rw [prod_mul_distrib]
    exact mul_le_mul_of_nonneg_right (hF A u) (bill_pos ..).le
  rw [box_prod A N (fun _ j => 3*toll ε j*Theta.toll (rate a) j),prod_const]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (by norm_num) (toll_nn he _)) (Theta.toll_pos ..).le)
    ((shell_le ha he N).trans hc) _

end Cable
end Plaquette
