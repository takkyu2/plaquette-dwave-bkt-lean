module

public import Plaquette.IPower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Uniform angular tails with a fixed rate independent of the length of the chain. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Circle
open Harmonic Filter Topology
variable {x y s t r a b d K : ℝ} {i j k : ℤ} {n N : ℕ}

theorem one_side (hx : 0 ≤ x) (ht : |t| ≤ 1) (k : ℤ) :
    ratio x k ≤ Real.exp (x*t^2-t*k) := by
  rw [ratio,Real.exp_sub,div_le_iff₀ (center_pos hx),div_mul_eq_mul_div,
    le_div_iff₀ (Real.exp_pos _),mul_comm (I x k)]
  exact (tilted hx t k).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (cosh_loss ht) hx)) (center_pos hx).le)

theorem any_side (hx : 0 ≤ x) (ht : |t| ≤ 1) (k : ℤ) :
    ratio x k ≤ Real.exp (x*t^2-t*|(k:ℝ)|) := by
  rcases le_total 0 (k:ℝ) with hk|hk
  · rw [abs_of_nonneg hk];exact one_side hx ht k
  rw [abs_of_nonpos hk]
  simpa [ratio_symm] using one_side hx ht (-k)

theorem chain_tail (hn : 5 ≤ n) (hp : 0 ≤ K) (k : ℤ) :
    chain n K k ≤ Real.exp (25*K-5*|(k:ℝ)|) := by
  have h₅ : (5:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : 0 < (n:ℝ) := by linarith
  have ht : |5/(n:ℝ)| ≤ 1 := by
    rw [abs_of_pos (by positivity),div_le_iff₀ hn',one_mul];exact h₅
  refine (pow_le_pow_left₀ (ratio_nonneg (by positivity : 0 ≤ n*K) k)
    (any_side (by positivity) ht k) n).trans_eq ?_
  rw [← Real.exp_nat_mul]
  congr 1
  field_simp
  ring

theorem step_tail (hp : 0 < K) (k : ℤ) :
    step K k ≤ Real.exp (25*K-5*|(k:ℝ)|) := by
  rw [step,Real.exp_le_exp,neg_div',div_le_iff₀ (by positivity)]
  nlinarith [sq_abs (k:ℝ),sq_nonneg (|(k:ℝ)|-5*K),sq_nonneg K]

theorem step_err (hn : 5 ≤ n) (hp : 0 < K) (hk : K ≤ b) (k : ℤ) :
    |chain n K k - step K k| ≤ Real.exp (25*b-5*|(k:ℝ)|) := by
  have he := Real.exp_le_exp.mpr (show 25*K-5*|(k:ℝ)| ≤ 25*b-5*|(k:ℝ)| by linarith)
  have h₁ := pow_nonneg (ratio_nonneg (by positivity : 0 ≤ n*K) k) n
  have h₂ : 0 ≤ step K k := (Real.exp_pos _).le
  rw [abs_le]
  change 0 ≤ chain n K k at h₁
  constructor <;> linarith only [he,h₁,h₂,chain_tail hn hp.le k,step_tail hp k]

end Circle
end Plaquette
