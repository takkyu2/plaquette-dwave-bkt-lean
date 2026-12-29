module

public import Plaquette.HeightLap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Fourier multipliers without choosing a basis in degenerate eigenspaces. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Height
open Tensor

variable {n : ℕ}
abbrev U (n : ℕ) := Q (lap_symm n)
abbrev freq (i : Site n) := level (lap_symm n) i

def coeff (f : Face n) : Face n := (U n)ᵀ *ᵥ f

theorem restore (f : Face n) : U n *ᵥ coeff f = f := by
  rw [coeff,mulVec_mulVec,unitR,one_mulVec]

theorem coef_unique {f g : Face n} (h : coeff f = coeff g) : f = g := by
  rw [← restore f,← restore g,h]

theorem coeff_dot (f g : Face n) :
    f ⬝ᵥ g = ∑ i, coeff f i * coeff g i := by
  change _ = coeff f ⬝ᵥ coeff g
  rw [coeff,mulVec_transpose,← dotProduct_mulVec,restore]

theorem coeff_energy (f : Face n) : f ⬝ᵥ f = ∑ i, coeff f i ^ 2 := by
  rw [coeff_dot]
  simp only [sq]

theorem coeff_lap (f : Face n) (i : Site n) :
    coeff (lap n *ᵥ f) i = freq i * coeff f i := by
  change mode (lap_symm n) i ⬝ᵥ (lap n *ᵥ f) = freq i * (mode (lap_symm n) i ⬝ᵥ f)
  rw [dotProduct_mulVec,← mulVec_transpose,(lap_symm n).eq,mode_eigen,
    smul_dotProduct,smul_eq_mul]

def kernel (n : ℕ) (p : ℝ → ℝ) : Op n :=
  U n * diagonal (fun i => p (freq i)) * (U n)ᵀ

theorem coeff_at (p : ℝ → ℝ) (f : Face n) (i : Site n) :
    coeff (kernel n p *ᵥ f) i = p (freq i)*coeff f i := by
  simp only [coeff,kernel,← mulVec_mulVec]
  rw [mulVec_mulVec,unitL,one_mulVec,mulVec_diagonal]

theorem kernel_symm (n : ℕ) (p : ℝ → ℝ) : (kernel n p).IsSymm := by
  simp [Matrix.IsSymm,kernel,Matrix.mul_assoc]

theorem kernel_const (n : ℕ) : kernel n (fun _ => 1) = 1 := by
  simp [kernel,diagonal_one,unitR,U]

theorem kernel_mul (n : ℕ) (p q : ℝ → ℝ) :
    kernel n (fun x => p x * q x) = kernel n p * kernel n q := by
  apply Matrix.ext_of_mulVec_single
  intro i
  apply coef_unique
  funext a
  rw [← mulVec_mulVec,coeff_at,coeff_at,coeff_at,mul_assoc]

theorem kernel_lap (n : ℕ) : kernel n (fun x => x) = lap n := by
  apply Matrix.ext_of_mulVec_single
  intro i
  apply coef_unique
  funext a
  rw [coeff_at,coeff_lap]

theorem kernel_add (n : ℕ) (p q : ℝ → ℝ) :
    kernel n (fun x => p x + q x) = kernel n p + kernel n q := by
  apply Matrix.ext_of_mulVec_single
  intro i
  apply coef_unique
  funext a
  rw [coeff_at,add_mulVec,coeff,coeff,mulVec_add,Pi.add_apply,add_mul]
  exact congrArg₂ (· + ·) (coeff_at p (Pi.single i 1) a) (coeff_at q (Pi.single i 1) a) |>.symm

theorem kernel_sub (n : ℕ) (p q : ℝ → ℝ) :
    kernel n (fun x => p x - q x) = kernel n p - kernel n q := by
  apply Matrix.ext_of_mulVec_single
  intro i
  apply coef_unique
  funext a
  rw [coeff_at,sub_mulVec,coeff,coeff,mulVec_sub,Pi.sub_apply,sub_mul]
  exact congrArg₂ (· - ·) (coeff_at p (Pi.single i 1) a) (coeff_at q (Pi.single i 1) a) |>.symm

theorem kernel_smul (n : ℕ) (c : ℝ) (p : ℝ → ℝ) :
    kernel n (fun x => c * p x) = c • kernel n p := by
  apply Matrix.ext_of_mulVec_single
  intro i
  apply coef_unique
  funext a
  rw [coeff_at,smul_mulVec,coeff,coeff,mulVec_smul,Pi.smul_apply,smul_eq_mul,mul_assoc]
  exact congrArg (c*·) (coeff_at p (Pi.single i 1) a).symm

theorem kernel_quad (p : ℝ → ℝ) (f : Face n) :
    f ⬝ᵥ (kernel n p *ᵥ f) = ∑ i, p (freq i)*coeff f i ^ 2 := by
  rw [coeff_dot]
  refine sum_congr rfl fun i _ => ?_
  rw [coeff_at]; ring

end Height
end Plaquette
