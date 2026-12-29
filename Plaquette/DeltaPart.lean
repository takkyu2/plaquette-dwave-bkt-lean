module

public import Plaquette.DeltaMark
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Real and imaginary charge weights are bounded functions of the sector label. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Bank
open Matrix NormedSpace Harmonic Filter Topology Tensor
open scoped Matrix.Norms.Operator
variable {ι : Type} [DecidableEq ι] [Fintype ι]
  {n j k : ℕ} {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]

open Track Cloud
open Flux hiding angle
set_option synthInstance.maxSize 4096
variable (c : Cell P I E) (β : ℝ) (X : Op (Mode n P)) (w : Winding)
  (s : AnglesR) (t : ℝ)

def part (b : Bool) (z : ℂ) := if b then z.im else z.re
def multiplier (b : Bool) (t : ℝ) (j : ℕ) := part b (Complex.exp (angle t * j))

theorem multiplier_le (b : Bool) (j : ℕ) : |multiplier b t j| ≤ 1 := by
  have he : ‖Complex.exp (angle t * j)‖ = 1 := by
    simp [angle,Complex.norm_exp]
  cases b
  · exact (Complex.abs_re_le_norm _).trans_eq he
  · exact (Complex.abs_im_le_norm _).trans_eq he

theorem split_jet (d b : Bool) :
    part b (jet c β X d w (angle t)) =
      piece c none β (marked X (multiplier b t)) d w := by
  rw [pieces]
  cases b <;> simp [jet,value,multiplier,part,Complex.re_sum,Complex.im_sum]

theorem part_sub (b : Bool) (x y : ℂ) : part b (x-y) = part b x - part b y := by
  cases b <;> rfl

theorem joined {x : ℂ} {A : ℝ} (h : ∀ b, |part b x| ≤ A) : ‖x‖ ≤ 2*A := by
  rw [two_mul]
  exact (Complex.norm_le_abs_re_add_abs_im x).trans (add_le_add (h false) (h true))

end Bank
end Plaquette
