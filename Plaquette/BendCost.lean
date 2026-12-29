module

public import Plaquette.LocalBend
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The cubic term in the corrected double commutator.
All estimates are local, even at fixed nonzero g. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


namespace Net
variable {κ I E : Type} [Fintype κ] [DecidableEq κ] [DecidableEq I]
    [Fintype E] (G : Net κ I E)


variable [DecidableEq E] {s : Finset I} (hs : s.card ≤ 64)
include hs

theorem bend_cost : ‖G.bend s‖ ≤ 4480000 := by
  rw [G.bend_sum]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun e _ => G.push_norm s e).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  linarith only [G.edge_cap hs]

theorem probe_difference {g : ℝ} (hg : 0 ≤ g) :
    ‖G.probe s g - G.pole s‖ ≤ 4480000*g := by
  rw [probe,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg hg,
    mul_comm g]
  exact mul_le_mul_of_nonneg_right (G.bend_cost hs) hg

omit hs in
theorem push_cost (s : Finset I) (e : E) : ‖lie G.hopping (G.pushEdge s e)‖ ≤ 4480000 := by
  rw [G.push_sum]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun f _ =>
    bracket_norm (G.T_norm f) (G.push_norm s e)).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  linarith only [G.touch_two e]

theorem cubic_cost {t : Finset I} (ht : t.card ≤ 64) :
    ‖lie (G.bend t) (lie G.hopping (G.bend s))‖ ≤ 180000000000000000 := by
  have he : ‖lie G.hopping (G.bend s)‖ ≤ 20070400000 := by
    rw [G.bend_sum,lie_last]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun e _ => G.push_cost s e).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    linarith only [G.edge_cap hs]
  exact (bracket_norm (G.bend_cost ht) he).trans (by norm_num)

end Net
end Lattice
end Plaquette
