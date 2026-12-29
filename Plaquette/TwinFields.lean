module

public import Plaquette.SectorBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Flat electron fields in both directions. The complex gauge for the second twist leaves the first in place. -/
@[expose] public section
noncomputable section
open Finset Filter Topology
namespace Plaquette
namespace Harmonic



open Matrix NormedSpace Flux
set_option synthInstance.maxSize 4096

abbrev Angles := Bool → ℂ
abbrev AnglesR := Bool → ℝ
abbrev Winding := Freq Bool

variable {n : ℕ}

def sweep (z : Angles) (e : Bond n) := wire e.2 (z e.2) e
def traceField (z : Angles) (e : Bond n) := (z e.2 • seam e.2) e
def axisLine (i : Bool) (s t : ℝ) : AnglesR := fun j => if j = i then t else s
def inR (t : AnglesR) : Angles := fun i => t i
def dir (j : Current n) : Winding := fun i => winding i j

theorem traceField_at (z : Angles) (e : Bond n) :
    traceField z e = (z false • seam false + z true • seam true : LinkField n) e := by
  rcases e with ⟨x,b⟩
  cases b <;> simp [traceField, seam, cross]

theorem sweep_at (z : Angles) (e : Bond n) :
    sweep z e = (wire false (z false) + wire true (z true) : LinkField n) e := by
  rcases e with ⟨x,b⟩
  cases b <;> simp [sweep, wire, weight, angle]

theorem phase_smul (j : Current n) (d : LinkField n) (a : ℂ) :
    phase j (a • d) = a * phase j d := by
  simp only [phase,Pi.smul_apply,smul_eq_mul, mul_assoc,mul_sum]

theorem shift_as_add (i : Bool) (z : ℂ) :
    (wire (n:=n) i z) = z • seam i + (z * (Complex.I / 2)) • Harmonic.gradient (chart i) := by
  funext e
  exact shift_complex _ _ _

def extra (p : AnglesR) (z : Angles) :=
  -(z false * (Complex.I / 2)) * p false - (z true * (Complex.I / 2)) * p true

theorem spread_degree (z : Angles) (j : Current n) :
    phase j (sweep z) =
      phase j (traceField z) + extra (fun i => outflow j (chart i)) z := by
  rw [show sweep z = (wire false (z false) + wire true (z true) : LinkField n) from
    funext (sweep_at z), show traceField z =
    (z false • seam false + z true • seam true : LinkField n) from funext (traceField_at z)]
  simp only [shift_as_add,phase_plus,phase_smul,phase_gradient,extra]
  ring

theorem real_line (i : Bool) (s t : ℝ) (e : Bond n) :
    Complex.exp (traceField (inR (axisLine i s (t+4*Real.pi))) e) =
      Complex.exp (traceField (inR (axisLine i s t)) e) := by
  unfold traceField inR axisLine
  by_cases h : e.2 = i
  · rw [ite_eq_left h,ite_eq_left h,seam_period]
  rw [ite_eq_right h,ite_eq_right h]

end Harmonic
end Plaquette
