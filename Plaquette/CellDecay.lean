module

public import Plaquette.CellPinch
public import Plaquette.HeatRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Uniform suppression of the excited subspace and a trace bound. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Cellar
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology
open scoped Matrix.Norms.L2Operator
variable {ι κ α : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable {A : Sq ι} {X Y B C P Q H K : Sq κ} {a b c δ t u s : ℝ}

theorem free_bound (X : Sq κ) (P : Sq κ) (h : Projection P) (hc : Commute X P)
    (hK : ∀ μ, Law μ → μ (X + c • P) ≤ a)
    (ht : 0 ≤ t) :
    ‖waitFor X t * P‖ ≤ Real.exp ((a-c)*t) := by
  have he : waitFor (X+c • P) t * P = Real.exp (t*c) • (waitFor X t * P) := by
    rw [waitFor,waitFor,smul_add,smul_smul,Matrix.exp_add_of_commute _ _
      ((hc.smul_left _).smul_right _),Matrix.mul_assoc,exp_right (A:=(t*c) • P) (P:=P) (x:=t*c),Matrix.mul_smul]
    rw [Matrix.smul_mul,h.idem]
  have hv := product_le (Beads.growth hK ht) (short h)
  rw [mul_one] at hv
  rw [waitFor] at he
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] at hv
  rw [sub_mul,mul_comm c,Real.exp_sub,le_div_iff₀ (Real.exp_pos _),mul_comm]
  exact hv

variable [Nonempty κ]

theorem matrix_trace_cost (X : Sq κ) : |X.trace| ≤ Fintype.card κ * ‖X‖ := by
  have he := (gibbs_law (show (0:Sq κ).IsSymm by rw [IsSymm,transpose_zero])).bound X
  change |(exp (0:Sq κ)*X).trace / (exp (0:Sq κ)).trace| ≤ _ at he
  rw [exp_zero,one_mul,Matrix.trace_one,abs_div,abs_of_pos (by positivity : 0 < (Fintype.card κ:ℝ)),
    div_le_iff₀ (by positivity),mul_comm] at he
  exact he

theorem trace_remainder (E : Corner ι κ) [Nonempty ι] (h : E.P.trace = Fintype.card ι)
    {A V : Sq ι} (hx : X * E.P = E.op A)
    (hb : E.P * B * E.P = E.op V) (hcost : ‖X * (1-E.P)‖ ≤ a)
    (hc : ‖B‖ ≤ b) :
    |(X*B).trace - (A*V).trace| ≤ Fintype.card κ * (a*b) := by
  have he : (X * E.P * B).trace = (A*V).trace := by
    rw [hx,← E.preserves h,E.mul,← hb,← Matrix.mul_assoc,trace_mul_comm _ E.P,
      ← Matrix.mul_assoc,E.left,← Matrix.mul_assoc,E.right]
  rw [← he,← trace_sub,← sub_mul,show X-X*E.P=X*(1-E.P) by rw [mul_sub,mul_one]]
  exact (matrix_trace_cost _).trans
    (mul_le_mul_of_nonneg_left (product_le hcost hc) (by positivity))

end Cellar
end Plaquette
