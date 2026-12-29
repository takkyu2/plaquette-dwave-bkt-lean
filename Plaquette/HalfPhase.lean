module

public import Plaquette.IntegerCoeff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Fourier expansion at half-integer frequencies, including the electron (odd) sectors. -/
@[expose] public section
noncomputable section
open Finset Filter Topology
namespace Plaquette
namespace Harmonic


def tone (m : ℤ) := Complex.I / 2 * (m : ℂ)

def Wave (F : ℂ → ℂ) (a : ℤ → ℂ) : Prop :=
  ∀ z, HasSum (fun m => Complex.exp (z * tone m) * a m) (F z)

def slot : Freq Unit ≃ ℤ where
  toFun m := m ()
  invFun k := fun _ => k
  left_inv _ := rfl
  right_inv _ := rfl

theorem tone_re (z : ℂ) (m : ℤ) : (z * tone m).re = -(z.im / 2) * m := by
  simp [tone,Complex.mul_re]
  ring

variable {F : ℂ → ℂ} {a b : ℤ → ℂ}

theorem Wave.scalar (h : Wave F a) :
    Laurent (fun z : Unit → ℂ => F (-2*Complex.I * z ())) (a ∘ slot) := by
  intro z
  have hr := slot.hasSum_iff.mpr (h (-2*Complex.I*z ()))
  apply hr.congr_fun
  intro m
  simp only [Function.comp_apply,phase,Fintype.sum_unique,show (default : Unit) = () from rfl,
    tone,show slot m = m () from rfl]
  have he : -2 * Complex.I * z () * (Complex.I / 2 * m ()) = z () * m () := by
    calc
      _ = -(Complex.I*Complex.I)*(z ()*m ()) := by ring
      _ = _ := by rw [Complex.I_mul_I,neg_neg,one_mul]
  rw [he]

theorem Wave.unique (h : Wave F a) (k : Wave F b) : a = b :=
  funext fun m => congrFun (h.scalar.unique k.scalar) (slot.symm m)

theorem Wave.symmetric (h : Wave F a) (he : ∀ z, F (-z) = F z) (m : ℤ) :
    a (-m) = a m := by
  have hr : Wave F (fun k => a (-k)) := by
    intro z
    rw [← he z]
    apply ((Equiv.neg ℤ).hasSum_iff.mpr (h (-z))).congr_fun
    intro k
    simp [tone]
  exact congrFun (hr.unique h) m

theorem Wave.estimate (h : Wave F a) (m : ℤ) (t M : ℝ)
    (hb : ∀ z : ℂ, z.im = -2*t → ‖F z‖ ≤ M) :
    Real.exp (t*m) * ‖a m‖ ≤ M := by
  have hr := h.scalar.estimate (fun _ => t) (slot.symm m) (M:=M) (fun x => hb _ (by
    simp [irot,Complex.mul_im]))
  simpa [phase,slot,Complex.mul_re] using hr

end Harmonic
end Plaquette
