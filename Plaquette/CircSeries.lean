module

public import Plaquette.ReadAxis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Scalar Laurent analysis on a circle. The coefficients use the integer pair charge with no rescaling of the angle. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Circle
open Harmonic Filter Topology
variable {x y s t r a b d K : ℝ} {i j k : ℤ} {n N : ℕ}

def Four (F : ℂ → ℂ) (a : ℤ → ℝ) :=
  ∀ z : ℂ, HasSum (fun j : ℤ => Complex.exp (z * j) * (a j:ℂ)) (F z)

variable {F G : ℂ → ℂ} {u v : ℤ → ℝ}

theorem Four.laurent (h : Four F u) :
    Laurent (fun z : Unit → ℂ => F (z ())) (fun m => ↑(u (m ()))) := by
  intro z
  exact (slot.hasSum_iff.mpr (h (z ()))).congr_fun fun m => by simp [phase,slot]

theorem Four.unique (h : Four F u) (k : Four F v) : u = v := by
  funext j
  exact Complex.ofReal_inj.mp (congrFun (h.laurent.unique k.laurent) (slot.symm j))

theorem Four.add (h : Four F u) (k : Four G v) :
    Four (fun z => F z + G z) (fun i => u i + v i) := by
  intro z; exact ((h z).add (k z)).congr_fun fun i => by simp [mul_add]

theorem Four.sub (h : Four F u) (k : Four G v) :
    Four (fun z => F z - G z) (fun i => u i - v i) := by
  intro z; exact ((h z).sub (k z)).congr_fun fun i => by simp [mul_sub]

theorem Four.mul (h : Four F u) (x : ℝ) :
    Four (fun z => x * F z) (fun i => x * u i) := by
  intro z; exact ((h z).mul_left (x:ℂ)).congr_fun fun i => by simp [mul_left_comm]

theorem Four.shift (h : Four F u) (k : ℤ) :
    Four (fun z => Complex.exp (z*k) * F z) (fun j => u (j-k)) := by
  intro z
  refine ((Equiv.subRight k).hasSum_iff.mpr ((h z).mul_left (Complex.exp (z*k)))).congr_fun
    fun j => ?_
  simp only [Function.comp_apply,Equiv.subRight_apply,Int.cast_sub,← mul_assoc,← Complex.exp_add]
  ring_nf

theorem Four.tilt (h : Four F u) (t : ℝ) :
    Four (fun z => F (t+z)) (fun j => Real.exp (t*j) * u j) := by
  intro z
  refine (h _).congr_fun fun j => ?_
  simp [add_mul,Complex.exp_add,mul_left_comm,mul_assoc]

theorem Four.symmetric (h : Four F u) (he : ∀ z, F (-z) = F z) (m : ℤ) :
    u (-m) = u m := by
  have hh : Four F (fun i => u (-i)) := by
    intro z
    rw [← he z]
    exact ((Equiv.neg ℤ).hasSum_iff.mpr (h (-z))).congr_fun fun i => by simp
  exact congrFun (hh.unique h) m

theorem Four.zero (h : Four F u) {M : ℝ} (hb : ∀ t : ℝ, ‖F (t*Complex.I)‖ ≤ M) :
    |u 0| ≤ M := by
  have hh := h.laurent.estimate 0 0 (M:=M) (fun f => by rw [zero_add];exact hb (f ()))
  simpa [phase_zero] using hh

theorem Four.positive (h : Four F u) {M l : ℝ}
    (hb : ∀ t : ℝ, ‖F (t*Complex.I) - M‖ ≤ M-l) : l ≤ u 0 :=
  h.laurent.floor (fun f => hb (f ()))

end Circle
end Plaquette
