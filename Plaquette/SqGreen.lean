module

public import Plaquette.RegKernel
public import Plaquette.WalkGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The lattice Green function, with mean zero fixed by the spectral inverse. A constant vector is the entire kernel. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Height
open Tensor

variable {n : ℕ}

theorem mass_lap (f : Face n) : ∑ x, (lap n *ᵥ f) x = 0 := by
  have ht : (1:Face n) ⬝ᵥ (lap n *ᵥ f) = 0 := by
    rw [dotProduct_mulVec,← mulVec_transpose,(lap_symm n).eq,lap_uniform,zero_dotProduct]
  simpa [dotProduct] using ht

theorem centered_mode {i : Site n} (hi : freq i ≠ 0) :
    ∑ x, mode (lap_symm n) i x = 0 := by
  have h := mass_lap (mode (lap_symm n) i)
  rw [mode_eigen] at h
  simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum] at h
  exact (mul_eq_zero.mp h).resolve_left hi

theorem gap {i : Site n} (hi : freq i ≠ 0) : 1 ≤ (side n:ℝ)^2*freq i := by
  have ht := poincare _ (centered_mode hi)
  rw [mode_norm,mode_eigen,dotProduct_smul,smul_eq_mul,mode_norm,mul_one] at ht
  exact ht

theorem kernel_zero (f : Face n) (hf : ∑ x, f x = 0) (hl : lap n *ᵥ f = 0) : f = 0 := by
  have ht := poincare f hf
  rw [hl,dotProduct_zero,mul_zero] at ht
  exact dotProduct_self_eq_zero.mp (le_antisymm ht (size_pos _))

def vol (n : ℕ) := (side n:ℝ)^2
theorem vol_pos (n : ℕ) : 0 < vol n := by unfold vol side; positivity
def average (f : Face n) := (∑ x, f x)/vol n
def flat (f : Face n) := f - average f • (1:Face n)

theorem center_mass (f : Face n) : ∑ x, flat f x = 0 := by
  simp only [flat,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.one_apply,mul_one,
    sum_sub_distrib,sum_const,card_univ,card_site,nsmul_eq_mul,Nat.cast_pow,average]
  change _ - vol n * (_/vol n) = 0
  rw [mul_div_cancel₀ _ (vol_pos n).ne',sub_self]

theorem center_uniform (f : Face n) : lap n *ᵥ flat f = lap n *ᵥ f := by
  rw [flat,mulVec_sub,mulVec_smul,lap_uniform,smul_zero,sub_zero]

theorem harmonic {f : Face n} (hl : lap n *ᵥ f = 0) : f = average f • (1:Face n) := by
  apply sub_eq_zero.mp
  exact kernel_zero (flat f) (center_mass f) ((center_uniform f).trans hl)

theorem coef_zero {f : Face n} (hf : ∑ x, f x = 0) {i : Site n} (hi : freq i = 0) :
    coeff f i = 0 := by
  have h₀ : lap n *ᵥ mode (lap_symm n) i = 0 :=
    (mode_eigen ..).trans (by change freq i • _ = _; rw [hi,zero_smul])
  change mode (lap_symm n) i ⬝ᵥ f = 0
  rw [harmonic h₀,smul_dotProduct]
  simp [dotProduct,hf]

theorem coeff_one {i : Site n} (hi : freq i ≠ 0) : coeff (1:Face n) i = 0 := by
  change mode (lap_symm n) i ⬝ᵥ (1:Face n) = 0
  simpa [dotProduct] using centered_mode hi

def inverseL (n : ℕ) := kernel n (fun x => x⁻¹)

theorem green_center (f : Face n) : ∑ x, (inverseL n *ᵥ f) x = 0 := by
  suffices h : (1:Face n) ⬝ᵥ (inverseL n *ᵥ f) = 0 by simpa [dotProduct] using h
  rw [coeff_dot]
  refine sum_eq_zero fun i _ => ?_
  rw [inverseL,coeff_at]
  by_cases hi : freq i = 0
  · simp [hi]
  rw [coeff_one hi,zero_mul]

theorem green_solve (f : Face n) : lap n *ᵥ (inverseL n *ᵥ f) = flat f := by
  apply coef_unique
  funext i
  rw [coeff_lap,inverseL,coeff_at]
  by_cases hi : freq i = 0
  · rw [coef_zero (center_mass f) hi,hi,zero_mul]
  rw [mul_inv_cancel_left₀ hi]
  have he : coeff (flat f) = coeff f - average f • coeff (1:Face n) := by
    rw [flat,coeff,coeff,coeff,mulVec_sub,mulVec_smul]
  rw [he,Pi.sub_apply,Pi.smul_apply,coeff_one hi,smul_zero,sub_zero]

theorem green_right (f : Face n) : inverseL n *ᵥ (lap n *ᵥ f) = flat f := by
  rw [mulVec_mulVec,inverseL,← kernel_lap,← kernel_mul]
  simp_rw [show ∀ x : ℝ, x⁻¹*x=x*x⁻¹ from fun _ => mul_comm _ _]
  rw [kernel_mul,kernel_lap,← mulVec_mulVec,← inverseL,green_solve]

end Height
end Plaquette
