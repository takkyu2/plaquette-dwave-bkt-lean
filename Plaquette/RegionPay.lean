module

public import Plaquette.RegionExt
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Pay first and second off-block terms with the local electronic excitation gap once per vertex. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Beads.Region
open Matrix NormedSpace Tensor Plaquette.Lattice Filter Topology
open scoped Matrix.Norms.L2Operator

variable {V E κ : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype κ] [DecidableEq κ]
  {A : Finset V} {s : E → Finset V} {d : ℕ} {M N g β : ℝ}

namespace Control
variable {G : Terms V E κ} (h : Control G A s d M N)
include h

omit [DecidableEq E] in
theorem spending {μ : Sq κ →ₗ[ℝ] ℝ} {q : V → ℝ} (hn : ∀ v, 0 ≤ q v)
    (hc : ∀ i, μ (1-G.P i) ≤ ∑ v ∈ s i, q v) (X : E → Sq κ)
    {a : ℝ} (ha : 0 ≤ a) (hx : ∀ i, ‖X i‖ ≤ a) :
    expense μ G.P X ≤ d*a*∑ v, q v := by
  refine local_expense _ _ s q hn hc ?_
  intro v
  refine (sum_le_sum fun i _ => hx i).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h.fan v)) ha

theorem pay (hg : 0 ≤ g) (hc : g*(d*(2*M)+d*fee d M) ≤ Local.gap)
    (μ : Sq κ →ₗ[ℝ] ℝ) (hl : Law μ) :
    g * (expense μ G.P G.R + expense μ G.P G.W) ≤ μ (G.base A) := by
  obtain ⟨q,hn,hb,hq⟩ := h.exc μ hl
  have hh := h.spending hn hq G.R (by linarith [h.pos]) h.first_cost
  have hu := h.spending hn hq G.W h.fee_nn h.second_cost
  refine (mul_le_mul_of_nonneg_left (add_le_add hh hu) hg).trans ?_
  rw [← add_mul,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hc (sum_nonneg fun v _ => hn v)).trans hb

end Control

end Beads.Region
end Plaquette
