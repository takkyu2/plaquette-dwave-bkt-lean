module

public import Plaquette.FarHeat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Commutation of differences and translations with every scalar function of the Laplacian. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Height
open Tensor

variable {n : ℕ}


def symbol (A : Op n) := (U n)ᵀ * A * U n

theorem symbol_mul (A B : Op n) : symbol (A*B) = symbol A * symbol B := by
  unfold symbol
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ (U n) (U n)ᵀ,unitR,mul_one]

theorem symbol_kernel (p : ℝ → ℝ) :
    symbol (kernel n p) = diagonal (fun i : Site n => p (freq i)) := by
  unfold symbol kernel
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,unitL,one_mul,Matrix.mul_assoc,unitL,mul_one]

theorem symbol_faithful {A B : Op n} (h : symbol A = symbol B) : A = B := by
  have hc (C : Op n) : U n * symbol C * (U n)ᵀ = C := by
    unfold symbol
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,unitR,one_mul,Matrix.mul_assoc,unitR,mul_one]
  rw [← hc A,h,hc]

theorem multiplier_comm {A : Op n} (h : Commute (lap n) A) (p : ℝ → ℝ) :
    Commute (kernel n p) A := by
  have he := congrArg symbol h.eq
  rw [symbol_mul,symbol_mul,← kernel_lap,symbol_kernel] at he
  apply symbol_faithful
  rw [symbol_mul,symbol_mul,symbol_kernel]
  ext i j
  have ht := congrFun (congrFun he i) j
  simp only [diagonal_mul,mul_diagonal] at ht ⊢
  by_cases hv : symbol A i j = 0
  · rw [hv,zero_mul,mul_zero]
  rw [mul_comm (symbol A i j)] at ht ⊢
  exact congrArg (fun x => p x * symbol A i j) (mul_right_cancel₀ hv ht)

theorem filter_along (p : ℝ → ℝ) (a : Bool) (f : Face n) :
    kernel n p *ᵥ (along n a *ᵥ f) = along n a *ᵥ (kernel n p *ᵥ f) := by
  rw [mulVec_mulVec,mulVec_mulVec,(multiplier_comm (along_lap n a) p).eq]

theorem filter_back (p : ℝ → ℝ) (a : Bool) (f : Face n) :
    kernel n p *ᵥ ((along n a)ᵀ *ᵥ f) = (along n a)ᵀ *ᵥ (kernel n p *ᵥ f) := by
  have h := congrArg Matrix.transpose (multiplier_comm (along_lap n a) p).eq
  rw [transpose_mul,transpose_mul,(kernel_symm _ _).eq] at h
  rw [mulVec_mulVec,mulVec_mulVec,h]

theorem filter_shift (p : ℝ → ℝ) (a : Site n) (f : Face n) :
    kernel n p *ᵥ (shift n a *ᵥ f) = shift n a *ᵥ (kernel n p *ᵥ f) := by
  rw [mulVec_mulVec,mulVec_mulVec,(multiplier_comm (shift_lap a) p).eq]

end Height
end Plaquette
