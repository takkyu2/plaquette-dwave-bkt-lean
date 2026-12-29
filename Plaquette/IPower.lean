module

public import Plaquette.ITaylor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The Nth power of each coefficient converges uniformly in the coupling above a positive lower bound. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Circle
open Harmonic Filter Topology
variable {x y s t r a b d K : ℝ} {i j k : ℤ} {n N : ℕ}

def step (x : ℝ) (k : ℤ) := Real.exp (-((k:ℝ)^2/(2*x)))
def chain (n : ℕ) (K : ℝ) (k : ℤ) := (ratio (n*K) k)^n

theorem one_step (k : ℤ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
    x^2 * |ratio x k - step x k| ≤ C := by
  obtain ⟨C,hc,h⟩ := local_all k
  refine ⟨C + ((k:ℝ)^2/2)^2,by positivity,fun x hx => ?_⟩
  have hp : 0 < x := by linarith
  let y := (k:ℝ)^2/(2*x)
  have hy : 0 ≤ y := by unfold y;positivity
  refine le_trans (mul_le_mul_of_nonneg_left (abs_sub_le (ratio x k) (1-y) (step x k))
    (sq_nonneg x)) ?_
  rw [mul_add]
  apply add_le_add
  · rw [abs_sub_comm,← abs_of_nonneg (sq_nonneg x),← abs_mul]
    rw [show x^2*(1-y-ratio x k) = error x k by unfold error y;field_simp;ring]
    exact h x hx
  exact (mul_le_mul_of_nonneg_left (exp_neg hy) (sq_nonneg x)).trans_eq
    (by unfold y;field_simp)

theorem step_pow (hn : 0 < n) (K : ℝ) (k : ℤ) : step (n*K) k ^ n = step K k := by
  unfold step
  rw [← Real.exp_nat_mul]
  congr 1
  by_cases h : K = 0
  · simp [h]
  field_simp

theorem mode (k : ℤ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ K : ℝ, 1 ≤ K →
    |chain n K k - step K k| ≤ C/n := by
  obtain ⟨C,hc,h⟩ := one_step k
  refine ⟨C,hc,fun n hn K hk => ?_⟩
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have hs : 1 ≤ n*K := one_le_mul_of_one_le_of_one_le hn' hk
  have h₁ : ‖ratio (n*K) k‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (ratio_nonneg (zero_le_one.trans hs) _)]
    exact ratio_le (zero_le_one.trans hs) _
  have h₂ : ‖step (n*K) k‖ ≤ 1 := by
    have : 0 < K := by linarith
    rw [Real.norm_eq_abs,step,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
    exact neg_nonpos.mpr (by positivity)
  have hv := pow_distance le_rfl h₁ h₂ n
  rw [Real.norm_eq_abs,Real.norm_eq_abs,one_pow,mul_one,step_pow hn] at hv
  refine hv.trans ?_
  rw [le_div_iff₀ hp,mul_right_comm,← sq]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le
    (le_mul_of_one_le_right hp.le hk) 2) (abs_nonneg _)).trans (h _ hs)

end Circle
end Plaquette
