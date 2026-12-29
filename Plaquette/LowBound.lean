module

public import Plaquette.LapMoment
public import Plaquette.TraceCell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Dimension-two Bernstein bounds for the spectral kernels. No continuous Fourier integrals or divisibility assumptions on the torus. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Height
open Tensor

variable {n : ℕ}

def Smooth (p : ℝ → ℝ) (j : ℕ) (M : ℝ) :=
  ∀ x ∈ Set.Icc (0:ℝ) 8, |p x| ≤ M*low x j ^ 6

variable {j k : ℕ} {M x : ℝ} {p : ℝ → ℝ}

theorem Smooth.nonneg (hp : Smooth p j M) : 0 ≤ M := by
  have h := hp 0 ⟨le_rfl,by norm_num⟩
  have h₀ : low 0 j = 1 := by
    clear h hp
    induction j with
    | zero => rfl
    | succ j ih => simp [low_next,mask,ih]
  rw [h₀,one_pow,mul_one] at h
  exact (abs_nonneg _).trans h

theorem Smooth.factor (hp : Smooth p j M) (hx : x ∈ Set.Icc (0:ℝ) 8) (hk : k ≤ 12) :
    ((spanR j:ℝ)^2)^k*x^k*p x^2 ≤ 9^k*M^2 := by
  obtain ⟨h,h'⟩ := (zoom hx j).1
  have hn : 0 ≤ x := hx.1
  have h₁ : p x^2 ≤ M^2 * low x j ^ 12 := by
    have ht := pow_le_pow_left₀ (abs_nonneg _) (hp x hx) 2
    rwa [sq_abs,mul_pow,← pow_mul,show 6*2=12 by decide] at ht
  refine (mul_le_mul_of_nonneg_left (h₁.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one h h' hk) (sq_nonneg _))) (by positivity)).trans ?_
  have hh := pow_le_pow_left₀ (show 0 ≤ (spanR j:ℝ)^2*x*low x j by positivity)
    ((low_band hx j).trans (show (8:ℝ) ≤ 9 by norm_num)) k
  rw [mul_pow,mul_pow] at hh
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hh (sq_nonneg M))

theorem Smooth.cost (hp : Smooth p j M) (hk : k ≤ 12) (f : Face n) :
    ((spanR j:ℝ)^2)^k*moment k (kernel n p *ᵥ f) ≤ 9^k*M^2*(f ⬝ᵥ f) := by
  rw [moment_sum,coeff_energy,Finset.mul_sum,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [coeff_at,mul_pow,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hp.factor (level_band i) hk) (sq_nonneg _)

theorem Smooth.energy (hp : Smooth p j M) {is : List Bool} (hk : is.length ≤ 12) (f : Face n) :
    ((spanR j:ℝ)^2)^is.length *
      ((derivs is (kernel n p *ᵥ f)) ⬝ᵥ (derivs is (kernel n p *ᵥ f))) ≤
      9^is.length*M^2*(f ⬝ᵥ f) := by
  have h := moment_deriv 0 (kernel n p *ᵥ f) is
  rw [base,zero_add] at h
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans (hp.cost hk f)

end Height
end Plaquette
