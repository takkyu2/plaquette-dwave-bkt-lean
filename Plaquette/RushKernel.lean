module

public import Plaquette.RushFlow
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Gaussian smearing of annihilation and creation operators, with the exact thermal shift. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Charge
open Matrix NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {ι κ J : Type} [Fintype κ] [DecidableEq κ]
  {A B C D X Y W H : CM κ} {K R a b t u v : ℝ} {s : Bool} {z : ℂ}

open MeasureTheory

def root := Real.sqrt Real.pi
theorem root_pos : 0 < root := Real.sqrt_pos.mpr Real.pi_pos

def kernel (b x : ℝ) :=
  (↑root:ℂ)⁻¹ * Complex.exp (-1*(x:ℂ)^2 + (-2*b*Complex.I)*x + (b:ℂ)^2)

def density (x : ℝ) := Real.exp (-1*x^2)
theorem density_pos (x : ℝ) : 0 < density x := Real.exp_pos _
def bill (b : ℝ) := root⁻¹ * Real.exp (b^2)
theorem bill_pos (b : ℝ) : 0 < bill b := mul_pos (inv_pos.mpr root_pos) (Real.exp_pos _)

theorem kernel_norm (b x : ℝ) : ‖kernel b x‖ = bill b * density x := by
  rw [kernel,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos root_pos,
    Complex.norm_exp,bill,density,mul_assoc (root⁻¹),← Real.exp_add]
  congr 2
  simp [pow_two,Complex.mul_re,add_comm]

theorem scalar_root : (((Real.pi:ℂ)/ -(-1:ℂ))^(1/2:ℂ)) = (↑root:ℂ) := by
  have he := integral_gaussian_complex (b:=1) (by simp)
  have hh : (∫ x : ℝ, Complex.exp (-1*(x:ℂ)^2)) = (↑root:ℂ) := by
    have ha := integral_smul_const (μ:=volume) (fun x : ℝ => Real.exp (-1*x^2)) (1:ℂ)
    rw [integral_gaussian] at ha
    simpa [root,Complex.real_smul,Complex.ofReal_exp] using ha
  simpa using he.symm.trans hh

theorem integral_kernel (b u : ℝ) :
    ∫ x : ℝ, kernel b x * Complex.exp ((u:ℂ)*Complex.I*x) =
      Complex.exp ((b:ℂ)^2 - ((u:ℂ)-2*b)^2/4) := by
  have he (x : ℝ) : kernel b x * Complex.exp ((u:ℂ)*Complex.I*x) =
      (↑root:ℂ)⁻¹ * Complex.exp (-1*(x:ℂ)^2+(((u:ℂ)-2*b)*Complex.I)*x+(b:ℂ)^2) := by
    rw [kernel,mul_assoc,← Complex.exp_add]
    congr 2
    ring
  simp_rw [he]
  rw [integral_const_mul,integral_cexp_quadratic (by norm_num),scalar_root,
    inv_mul_cancel_left₀ (by exact_mod_cast root_pos.ne' : (↑root:ℂ) ≠ 0),
    mul_pow,Complex.I_sq]
  congr 1
  ring

end Charge
end Plaquette
