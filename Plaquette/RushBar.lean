module

public import Plaquette.RushPiece
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Bounds for the extensive insertion and its adjoint. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Charge
open Matrix NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {ι κ J : Type} [Fintype κ] [DecidableEq κ]
  {A B C D X Y W H : CM κ} {K R a b t u v : ℝ} {s : Bool} {z : ℂ}

variable [Fintype ι] {E A₀ B₀ : ι × Bool → CM κ} {C₀ : ι → CM κ}

def count (ι : Type) [Fintype ι] := (Fintype.card ι:ℝ)
theorem count_nn (ι : Type) [Fintype ι] : 0 ≤ count ι := by unfold count;positivity
theorem count_pos (ι : Type) [Fintype ι] [Nonempty ι] : 0 < count ι := by unfold count;positivity

def test (A B : ι × Bool → CM κ) (C : ι → CM κ) (w : Bool → ℂ) :=
  ∑ i : ι × Bool, term (w i.2) (A i) (B i) (C i.1)

variable (h : Kit H E A₀ B₀ C₀ R) {w : Bool → ℂ}
include h

theorem Kit.test_cost (hw : ∀ s, ‖w s‖ ≤ 2) :
    ‖test A₀ B₀ C₀ w‖ ≤ 8 * R^2 * count ι ∧
    variation E false (test A₀ B₀ C₀ w) ≤ 16 * R^2 * count ι := by
  have hc (i : ι × Bool) := term_cost (h.paid i) (h.passed i) (h.last i.1) (hw i.2)
  constructor
  · refine (norm_sum_le ..).trans ((sum_le_sum fun i _ => (hc i).1).trans_eq ?_)
    rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Fintype.card_bool,count]
    push_cast
    ring
  refine (var_sum ..).trans ((sum_le_sum fun i _ => (hc i).2).trans_eq ?_)
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Fintype.card_bool,count]
  push_cast
  ring

theorem Kit.variation_test (hw : ∀ s, ‖w s‖ ≤ 2) (P : CM κ) :
    variation E false (test A₀ B₀ C₀ w * P) ≤
      16 * R^2 * count ι * ‖P‖ + 8 * R^2 * count ι * variation E false P := by
  obtain ⟨hl,hv⟩ := h.test_cost hw
  exact (var_mul E false false ..).trans
    (add_le_add (mul_le_mul_of_nonneg_right hv (norm_nonneg _))
      (mul_le_mul_of_nonneg_right hl (var_nn ..)))

end Charge
end Plaquette
