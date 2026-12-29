module

public import Plaquette.RegionLimit
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Volume-free imaginary-time control for the original and the transformed evolution. -/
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

theorem rem_bound (hc : Small d M g) :
    g * (thirdCost (2*d) M (A.card*((d+1:ℝ)*M)) + ∑ i, ‖G.W i‖) ≤ A.card := by
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl h.W_cost) hc.pos).trans ?_
  have he : thirdCost (2*d) M (A.card*((d+1:ℝ)*M)) + A.card*((d+1:ℝ)*fee d M)
      = A.card * remainder d M := by
    unfold remainder thirdCost
    ring
  rw [he,mul_left_comm]
  exact mul_le_of_le_one_right (by positivity) hc.tail

theorem transformed (hc : Small d M g) (μ : Sq κ →ₗ[ℝ] ℝ) (hl : Law μ) :
    μ (rot G.shift g (-(G.energy A g))) ≤
      g^2 * (A.card * ((d+1:ℝ)*N+1)) := by
  have hv := compare2 hc.pos h.radius hc.size h.core_ext h.T_ext h.level_ext
    h.project h.project h.no_first h.no_second h.first_order h.second_order hl (h.pay hc.pos hc.high μ hl)
  exact hv.trans (mul_le_mul_of_nonneg_left
    ((add_le_add h.low_cost (h.rem_bound hc)).trans_eq (by ring)) (sq_nonneg _))

def price (d : ℕ) (N : ℝ) := 2*((d+1:ℝ)*N+1)

omit [DecidableEq E] in
theorem price_pos : 0 ≤ price d N := by have := h.pos'; unfold price; positivity

theorem response (hc : Small d M g) (hb : 0 ≤ β) (hu : β*g^2 ≤ 2)
    (μ : Sq κ →ₗ[ℝ] ℝ) (hl : Law μ) :
    μ (rot G.shift g ((-β) • G.energy A g)) ≤ A.card * price d N := by
  rw [neg_smul,← smul_neg,rot_scale,map_smul,smul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (h.transformed hc μ hl) hb).trans ?_
  rw [← mul_assoc]
  have hh := h.pos'
  exact (mul_le_mul_of_nonneg_right hu (by positivity)).trans_eq (by unfold price;ring)

theorem end_charge (hc : Small d M g) : 2 * ‖G.shift‖ * g ≤ A.card := by
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.shift_cost
    (by norm_num : (0:ℝ) ≤ 2)) hc.pos).trans ?_
  rw [mul_left_comm, mul_assoc (A.card:ℝ)]
  exact mul_le_of_le_one_right (by positivity) hc.cost

theorem evolved (hc : Small d M g) (hb : 0 ≤ β) (hu : β*g^2 ≤ 2) :
    ‖exp ((-β) • G.energy A g)‖ ≤ Real.exp (A.card * (price d N+1)) := by
  have hv := after_similarity (S:=G.shift) (X:=(-β) • G.energy A g)
    hc.pos zero_le_one (h.response hc hb hu)
  rw [one_smul,mul_one] at hv
  exact hv.trans (Real.exp_le_exp.mpr (by linarith only [h.end_charge hc]))

theorem short (hc : Small d M g) {v : V} {X : Sq κ}
    (hx : Enabled G.Z (incident univ s v) X) (hb : ‖X‖ ≤ 1) :
    ‖rot G.shift g X‖ ≤ 3 := by
  have hh := h.pos
  have hp := hc.pos
  have he : 12*M*((2*d:ℕ):ℝ)*g ≤ 1 := by
    linarith only [hc.size,show 0 ≤ M*((2*d:ℕ):ℝ)*g by positivity]
  refine (short_range h.radius he hc.pos hx).trans ((mul_le_of_le_one_right
    (Real.exp_pos _).le hb).trans ?_)
  refine (Real.exp_le_exp.mpr ?_).trans (show Real.exp 1 ≤ 3 by linarith [Real.exp_one_lt_d9])
  have hq : ((incident univ s v).card:ℝ) ≤ ((2*d:ℕ):ℝ) :=
    Nat.cast_le.mpr ((h.fan v).trans (by omega))
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 12*M))
    hc.pos).trans he

end Control

end Beads.Region
end Plaquette
