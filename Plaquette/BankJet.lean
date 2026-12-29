module

public import Plaquette.BankOffset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! An entire finite charge generating function for the selected and complete winding masses. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Bank
open Matrix NormedSpace Harmonic Filter Topology Tensor
open scoped Matrix.Norms.Operator
variable {ι : Type} [DecidableEq ι] [Fintype ι]
  {n j k : ℕ} {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]

variable {c d : Cell P I E} {a : ℝ} (β : ℝ) (z : LinkField n)

def value (c : Cell P I E) (β : ℝ) (X : Op (Mode n P)) (b : Bool) (w : Winding) (j : ℕ) :=
  piece c (some j) β (block (some j) X) b w

def jet (c : Cell P I E) (β : ℝ) (X : Op (Mode n P)) (b : Bool) (w : Winding) (z : ℂ) :=
  ∑ j ∈ counts (Mode n P), Complex.exp (z * j) * (value c β X b w j:ℂ)

variable (X : Op (Mode n P)) (b : Bool) (w : Winding)

theorem smooth (c : Cell P I E) : Differentiable ℂ (jet c β X b w) :=
  Differentiable.fun_sum fun _ _ => ((differentiable_id.mul_const _).cexp).mul_const _

theorem all_counts (c : Cell P I E) :
    piece c none β (block none X) b w = ∑ j ∈ counts (Mode n P), value c β X b w j := by
  have he : marked X (fun _ => 1) = block none X := by
    simp [marked,diagonal_one]
  simpa only [one_mul,he,value] using pieces c β X (fun _ => 1) b w

theorem origin (c : Cell P I E) :
    jet c β X b w 0 = ↑(piece c none β (block none X) b w) := by
  simp [jet,all_counts,Complex.ofReal_sum]

theorem Offset.real (h : Offset c d a) :
    jet c β X b w ↑(β*a) = ↑(piece d none β (block none X) b w) := by
  rw [jet,all_counts,Complex.ofReal_sum]
  refine sum_congr rfl fun k hk => ?_
  simp only [value,h.money _ hk,Complex.ofReal_mul,Complex.ofReal_exp,
    Complex.ofReal_natCast]

end Bank
end Plaquette
