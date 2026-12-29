module

public import Plaquette.Wire
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! Pairing opposite oriented link matrices under real and imaginary changes
of the total twist. -/
@[expose] public section
noncomputable section
open Matrix Finset NormedSpace
open scoped ComplexConjugate
namespace Plaquette
namespace Flux
open Tensor

variable {ι : Type}

def oriented (A : Sq ι) (z : ℂ) := dbl (z • liftR A)
def turn (A : Sq ι) (a t : ℝ) := oriented A (Complex.exp (angle a t))
def rotor (A : Sq ι) (a t : ℝ) := turn A a t + (turn A a t)ᵀ

def bias (A : Sq ι) (a : ℝ) (z : ℂ) :=
  oriented A (Complex.exp (angle a z)) + oriented Aᵀ (Complex.exp (-angle a z))

theorem scale_z (A : Sq ι) (z : ℂ) (b : ℝ) :
    oriented A (↑b * z) = b • oriented A z := by
  ext ⟨i,k⟩ ⟨j,l⟩
  cases k <;> cases l <;> simp [oriented,dbl] <;> ring

theorem add_z (A : Sq ι) (z w : ℂ) :
    oriented A (z+w) = oriented A z + oriented A w := by
  rw [oriented,add_smul,dbl_add]; rfl

theorem plane (a t : ℝ) :
    star (Complex.exp (-angle a t)) = Complex.exp (angle a t) := by
  simp [angle,← Complex.exp_conj]

theorem split_angle (a : ℝ) (z : ℂ) :
    angle a z = (↑(-(z.im*a)) : ℂ) + angle a z.re := by
  apply Complex.ext <;> simp [angle]

theorem split_bias (A : Sq ι) (a : ℝ) (z : ℂ) :
    bias A a z = Real.exp (-(z.im*a)) • turn A a z.re +
      Real.exp (z.im*a) • (turn A a z.re)ᵀ := by
  rw [bias,split_angle,neg_add,← Complex.ofReal_neg,neg_neg,Complex.exp_add,
    Complex.exp_add,← Complex.ofReal_exp,← Complex.ofReal_exp,scale_z,scale_z]
  unfold turn oriented
  rw [dbl_transpose,plane]

theorem physical_bias (A : Sq ι) (a t : ℝ) : bias A a t = rotor A a t := by
  simp [split_bias,rotor]

theorem cosh_bias (A : Sq ι) (a : ℝ) (z : ℂ) :
    symmPart (bias A a z) = Real.cosh (z.im*a) • rotor A a z.re := by
  rw [split_bias,symmPart,transpose_add,transpose_smul,transpose_smul,transpose_transpose,
    Real.cosh_eq,rotor]
  module

theorem cos_angle (a t s : ℝ) :
    Complex.exp (angle a (↑(t+s))) + Complex.exp (angle a (↑(t-s))) =
      (↑(2 * Real.cos (s*a)) : ℂ) * Complex.exp (angle a t) := by
  rw [show angle a (↑(t+s)) = ↑(s*a)*Complex.I + angle a t by
        simp only [angle,Complex.ofReal_add,Complex.ofReal_mul]; ring,
      show angle a (↑(t-s)) = -↑(s*a)*Complex.I + angle a t by
        simp only [angle,Complex.ofReal_sub,Complex.ofReal_mul]; ring,
      Complex.exp_add,Complex.exp_add,Complex.ofReal_mul (2:ℝ),Complex.ofReal_ofNat,Complex.ofReal_cos,
      Complex.cos]
  ring

theorem turn_pair (A : Sq ι) (a t s : ℝ) :
    turn A a (t+s) + turn A a (t-s) = (2 * Real.cos (s*a)) • turn A a t := by
  rw [turn,turn,← add_z,cos_angle,scale_z]; rfl

theorem rotor_pair (A : Sq ι) (a t s : ℝ) :
    rotor A a (t+s) + rotor A a (t-s) = (2 * Real.cos (s*a)) • rotor A a t := by
  rw [rotor,rotor,add_add_add_comm,← transpose_add,turn_pair,transpose_smul,← smul_add]
  rfl

theorem rotor_symmetric (A : Sq ι) (a t : ℝ) : (rotor A a t).IsSymm := by
  rw [IsSymm,rotor,transpose_add,transpose_transpose,add_comm]

end Flux
end Plaquette
