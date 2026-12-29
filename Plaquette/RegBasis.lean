module

public import Plaquette.RegScalar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Strict positivity, propagation, the update law and the charge bound for the modified covariances. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Height
open Tensor

variable {n : ℕ}

def reg (n j : ℕ) := kernel n (fun x => regCut x j)
def smooth (n j : ℕ) := kernel n (fun x => regPass x j)
def inc (n j : ℕ) := kernel n (fun x => regSlice x j)

theorem kerConstant (n : ℕ) (c : ℝ) : kernel n (fun _ => c) = c • 1 := by
  simpa only [mul_one,kernel_const] using kernel_smul n c (fun _ => 1)

theorem reg_eq (n j : ℕ) : reg n j = early n j - hold j • 1 := by
  unfold reg regCut
  rw [kernel_sub,kerConstant,kernel_sum (range j) n (fun i x => shell x i)]
  rfl

theorem smooth_eq (n j : ℕ) : smooth n j = blur n j + hold j • lap n := by
  unfold smooth regPass
  rw [kernel_add,kernel_smul,kernel_lap]
  rfl

theorem inc_eq (n j : ℕ) : inc n j = slice n j + (hold j-hold (j+1)) • 1 := by
  unfold inc regSlice
  rw [kernel_add,kerConstant]
  rfl

theorem reg_local (n j : ℕ) : Localized (12*spanR j) (reg n j) := by
  rw [reg_eq]
  exact (early_local n j).sub ((Localized.one _).smul _)

theorem Localized.add {a : ℕ} {A B : Op n} (h : Localized a A)
    (k : Localized a B) : Localized a (A+B) := by
  intro o r f hv x hx
  rw [add_mulVec,Pi.add_apply,h hv x hx,k hv x hx,add_zero]

theorem smooth_local (n j : ℕ) : Localized (12*spanR j) (smooth n j) := by
  rw [smooth_eq]
  have := span_pos j
  exact (blur_local n j).add (((lap_local n).smul _).mono (by omega))

theorem inc_local (n j : ℕ) : Localized (24*spanR j) (inc n j) := by
  rw [inc_eq]
  exact (slice_local n j).add ((Localized.one _).smul _)

theorem start_reg (n : ℕ) : reg n 0 = (1/16:ℝ) • 1 := by simp [reg_eq,hold,early]

theorem step_reg (n j : ℕ) : reg n (j+1) = reg n j + inc n j := by
  unfold reg inc
  simp only [reg_step]
  rw [kernel_add]

theorem reg_id (n j : ℕ) : 1 - lap n * reg n j = smooth n j := by
  unfold reg smooth
  rw [← kernel_lap,← kernel_mul,← kernel_const n,← kernel_sub]
  simp only [reg_remain]

theorem strict {p : ℝ → ℝ} (h : ∀ x ∈ Set.Icc (0:ℝ) 8, 0 < p x)
    {f : Face n} (hf : f ≠ 0) : 0 < f ⬝ᵥ (kernel n p *ᵥ f) := by
  rw [kernel_quad]
  have hn : coeff f ≠ 0 := by
    intro he
    exact hf (coef_unique (by rw [he]; simp [coeff]))
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  exact sum_pos' (fun a _ => mul_nonneg (h _ (level_band a)).le (sq_nonneg _))
    ⟨i,mem_univ _,mul_pos (h _ (level_band i)) (sq_pos_of_ne_zero hi)⟩

theorem inc_pos (j : ℕ) {f : Face n} (hf : f ≠ 0) : 0 < f ⬝ᵥ (inc n j *ᵥ f) :=
  strict (p:=fun x => regSlice x j) (fun _ hx => reg_nonneg hx j) hf

theorem smooth_pos (j : ℕ) {f : Face n} (hf : f ≠ 0) : 0 < f ⬝ᵥ (smooth n j *ᵥ f) :=
  strict (p:=fun x => regPass x j) (fun _ hx => (reg_strict hx j).1) hf

theorem inc_least (j : ℕ) (f : Face n) :
    f ⬝ᵥ (slice n j *ᵥ f) ≤ 4*(f ⬝ᵥ (inc n j *ᵥ f)) := by
  rw [inc,slice,kernel_quad,kernel_quad,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [reg_positive (level_band i) j]) (sq_nonneg _)

theorem inc_charge (j a : ℕ) {o : Site n} {f : Face n} (h : Within o (a*spanR j) f) :
    (∑ x, f x)^2 ≤ 32*(2*(a:ℝ)+25)^2 * (f ⬝ᵥ (inc n j *ᵥ f)) := by
  refine (net_cost j a h).trans ?_
  exact (mul_le_mul_of_nonneg_left (inc_least j f)
    (show 0 ≤ 8*(2*(a:ℝ)+25)^2 by positivity)).trans_eq (by ring)

end Height
end Plaquette
