module

public import Plaquette.FiniteCone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The true filter and covariance are polynomials of bounded propagation on each torus. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Height
open Tensor

variable {n : ℕ}

theorem kernel_pow (n : ℕ) (p : ℝ → ℝ) (j : ℕ) :
    kernel n (fun x => p x ^ j) = kernel n p ^ j := by
  induction j with
  | zero => simp only [pow_zero,kernel_const]
  | succ j ih =>
    simp only [pow_succ]
    rw [kernel_mul,ih]

theorem kernel_sum {ι : Type} (s : Finset ι) (n : ℕ) (p : ι → ℝ → ℝ) :
    kernel n (fun x => ∑ i ∈ s, p i x) = ∑ i ∈ s, kernel n (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [kernel]
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    rw [kernel_add,ih]

def screen (n j : ℕ) := kernel n (fun x => low x j)
def keep (n j : ℕ) := kernel n (fun x => mask x j)
def blur (n j : ℕ) := kernel n (fun x => pass x j)
def slice (n j : ℕ) := kernel n (fun x => shell x j)
def early (n j : ℕ) := ∑ i ∈ range j, slice n i

theorem keep_eq (n j : ℕ) :
    keep n j = 1 - ((spanR j:ℝ)^2/8) • (lap n * screen n j) := by
  unfold keep mask screen
  simp only [mul_assoc]
  rw [kernel_sub,kernel_const,kernel_smul,kernel_mul,kernel_lap]

theorem screen_next (n j : ℕ) :
    screen n (j+1) = screen n j * keep n j := kernel_mul n _ _

theorem screen_local (n j : ℕ) : Localized (spanR j - 1) (screen n j) := by
  induction j with
  | zero =>
    simp only [screen,low,kernel_const]
    exact Localized.one _
  | succ j ih =>
    have hp := span_pos j
    have hk : Localized (spanR j) (keep n j) := by
      rw [keep_eq]
      exact (Localized.one _).sub (((lap_local n).mul ih).smul _ |>.mono (by omega))
    rw [screen_next,span_next]
    exact (ih.mul hk).mono (by omega)

theorem keep_local (n j : ℕ) : Localized (spanR j) (keep n j) := by
  have hp := span_pos j
  rw [keep_eq]
  exact (Localized.one _).sub
    ((((lap_local n).mul (screen_local n j)).smul _).mono (by omega))

theorem blur_local (n j : ℕ) : Localized (12*spanR j) (blur n j) := by
  unfold blur pass
  rw [kernel_pow]
  exact ((screen_local n j).pow 12).mono (by omega)

theorem slice_eq (n j : ℕ) :
    slice n j = ((spanR j:ℝ)^2/8) •
      (screen n j ^ 13 * ∑ i ∈ range 12, keep n j ^ i) := by
  unfold slice shell screen keep
  simp only [mul_assoc]
  rw [kernel_smul,kernel_mul,kernel_pow,
    kernel_sum (range 12) n (fun i x => mask x j ^ i)]
  simp only [kernel_pow]

theorem slice_local (n j : ℕ) : Localized (24*spanR j) (slice n j) := by
  rw [slice_eq]
  have hk : Localized (11*spanR j) (∑ i ∈ range 12, keep n j ^ i) := by
    refine Localized.sum fun i hi => ((keep_local n j).pow i).mono ?_
    exact Nat.mul_le_mul_right _ (by have := mem_range.mp hi; omega)
  exact ((((screen_local n j).pow 13).mul hk).smul _).mono (by omega)

theorem early_local (n j : ℕ) : Localized (12*spanR j) (early n j) := by
  refine Localized.sum fun i hi => (slice_local n i).mono ?_
  have h : spanR (i+1) ≤ spanR j :=
    Nat.pow_le_pow_right (by decide) (mem_range.mp hi)
  rw [span_next] at h
  omega

end Height
end Plaquette
