module

public import Plaquette.RoseReal
public import Plaquette.CanopyShape
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Combining the two real electronic charges into the complex source. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Tensor
namespace Rose
set_option synthInstance.maxSize 4096

variable {I : Type} [Fintype I] [DecidableEq I]

variable {n d : ℕ} {T : Type} [Fintype T] [DecidableEq T] {r : T → T}
    {c : Bool → T → ℂ} {P D Z : ℝ}
open Crystal Canopy


def dye (b : Bool) (z : ℝ) : ℂ :=
  if b then Complex.I * (z:ℂ) else (z:ℂ)

def tint (A : Pair T) (b : Bool) (t : T) := dye b (A b t)

theorem dye_norm (b : Bool) (z : ℝ) : ‖dye b z‖ = |z| := by cases b <;> simp [dye]

def Flip (r : T → T) (A : Pair T) :=
  (∀ t, A false (r t) = - A false t) ∧ ∀ t, A true (r t) = A true t

omit [Fintype T] [DecidableEq T] in
theorem Flip.twin {A : Pair T} (h : Flip r A) : Twin r (tint A) := by
  constructor
  intro b t
  cases b <;> simp [tint,dye,h.1,h.2]

def line {X : Type} (A : Pair T) (f : X → ℝ) : Pair (X × T) :=
  fun b x => A b x.2 * f x.1

omit [DecidableEq T] in
theorem real_ray (A : Pair T) (u : Grid n d → ℝ) (b : Bool) {p : ℝ}
    (h : Canopy.Fits (tint A) P D p (beam (tint A) b u)) :
    Canopy.Fits (tint A) P D p (cx (line A u b)) := by
  refine ⟨h.1,fun z hz => ?_⟩
  cases b
  · have he : cx (line A u false) = beam (tint A) false u := by
      funext x
      simp [beam,tint,dye,cx,line]
    rw [he]; exact h.2 _ hz
  · have he : z • cx (line A u true) =
        (-Complex.I*z) • beam (tint A) true u := by
      funext x
      simp only [Pi.smul_apply,cx,beam,line,tint,dye,ite_true,Complex.ofReal_mul,smul_eq_mul]
      linear_combination z * ↑(A true x.2) * ↑(u x.1) * Complex.I_sq
    rw [he]
    exact h.2 _ (by simp [hz])

end Rose
end Surface
end Plaquette
