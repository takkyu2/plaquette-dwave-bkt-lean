module

public import Plaquette.EdgeCredit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! An individual vortex harmonic is exactly a Gaussian moment of an exponential on the dual faces. The external field is kept outside the covariance. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Height
open Tensor

variable {n : ℕ}


def realLetter (s : ℝ) (A : Flow n) := s⁻¹ • A
def imagLetter (s : ℝ) (m : Site n → ℤ) := (2*Real.pi*s) • Jacobi.z m
def bare (s : ℝ) (f : Flow n) (u : Face n) (A : Flow n) (m : Site n → ℤ) :=
  Complex.exp ((↑(edge A f/s^2-cost A/(2*s^2):ℝ):ℂ) -
    (↑(2*Real.pi*(Jacobi.z m ⬝ᵥ u):ℝ):ℂ)*Complex.I)
def gasTerm (s : ℝ) (f : Flow n) (u : Face n) (A : Flow n) (m : Site n → ℤ) (C : Op n) :=
  bare s f u A m * heat C (curl (realLetter s A)) (imagLetter s m)

theorem curl_smul (t : ℝ) (J : Flow n) : curl (t • J) = t • curl J := by
  rw [curl,curl,Pi.smul_apply,Pi.smul_apply,mulVec_smul,mulVec_smul,smul_sub]

theorem rot_smul (t : ℝ) (x : Face n) : rot (t • x) = t • rot x := by
  funext a; cases a <;> simp [rot,mulVec_smul]

theorem cost_real (s : ℝ) (A : Flow n) : cost (realLetter s A) = cost A / s^2 := by
  rw [cost,realLetter,smul_edge,edge_smul,cost]; ring

theorem bare_norm (s : ℝ) (f : Flow n) (u : Face n) (A : Flow n) (m : Site n → ℤ) :
    ‖bare s f u A m‖ = Real.exp (edge A f/s^2) * Real.exp (-cost (realLetter s A)/2) := by
  rw [bare,Complex.norm_exp,Complex.sub_re,Complex.ofReal_re,Complex.mul_I_re,
    Complex.ofReal_im,neg_zero,sub_zero,cost_real,← Real.exp_add]
  congr 1
  ring

theorem gas_eq {s : ℝ} (hs : 0 < s) (f : Flow n) (u : Face n) (A : Flow n) (m : NeutralZ n) :
    gasTerm s f u A m.val (inverseL n) = planeGas (s^2) f u A m := by
  have ht : 2*Real.pi*s*s⁻¹ = 2*Real.pi := by field_simp
  rw [gasTerm,realLetter,imagLetter,curl_smul,heat,quadC,bil_smul,bil_smul,bil_smul,ht,
    bare,planeGas,project_cost,vortex,dotProduct_sub,← Complex.exp_add,← Complex.exp_add]
  congr 1
  unfold chargeZ Jacobi.q bil lift
  push_cast
  ring

theorem split_gas (s : ℝ) (f : Flow n) (u : Face n) (A : Flow n) (m : Site n → ℤ)
    (C D : Op n) :
    gasTerm s f u A m (C+D) = gasTerm s f u A m C *
      heat D (curl (realLetter s A)) (imagLetter s m) := by
  rw [gasTerm,gasTerm,heat_join,mul_assoc]

theorem initial_credit (s : ℝ) (f : Flow n) (u : Face n) (A : Flow n) (m : Site n → ℤ)
    (C : Op n) :
    ‖gasTerm s f u A m C‖ * credit C (realLetter s A) =
      Real.exp (edge A f/s^2) * Real.exp (-bil C (imagLetter s m) (imagLetter s m)/2) := by
  rw [gasTerm,norm_mul,bare_norm,mul_assoc (Real.exp _) (Real.exp _),mul_assoc (Real.exp _)
    (_ * _),heat_start]

end Height
end Plaquette
