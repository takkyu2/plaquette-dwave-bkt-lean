module

public import Plaquette.BendMatch
public import Plaquette.Calm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Average the doubly nested commutators with one projector on
the two ends, or on the unique end left unpaired. -/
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


variable {s t : Finset I} {μ : Sq κ →ₗ[ℝ] ℝ} {u : ℝ}
    (h : Law μ) (hu : 0 ≤ u) (hc : G.Cold μ u) (ht' : t.card ≤ 64)
include h hu hc ht'

theorem matched_error (e : E) :
    |μ (G.coupling s t e e) + μ (G.coCost s t e)| ≤ 8192000*u := by
  have ht := h.tail_replace (G.P_proj e) (G.coupling s t e e)
  rw [G.within_coupling,map_neg,sub_neg_eq_add] at ht
  refine ht.trans ?_
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (G.pair_cold h hu hc e)
    (by norm_num : (0:ℝ) ≤ 2)) (G.coupling_norm s ht' e e) (norm_nonneg _)
    (by positivity)).trans_eq (by ring)

theorem different_error {e f : E} (he : f ≠ e) :
    |μ (G.coupling s t e f)| ≤ 4096000*u := by
  obtain ⟨i,hi⟩ := G.past_coupling s t he
  refine (h.tail_miss (G.site i).P_proj hi).trans ?_
  have hl : Real.sqrt (μ (1-(G.site i).P)) ≤ u := Real.sqrt_le_iff.mpr ⟨hu,hc i⟩
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 2))
    (G.coupling_norm s ht' e f) (norm_nonneg _) (by positivity)).trans_eq (by ring)

variable [DecidableEq E]

theorem one_matching (e : E) :
    |(∑ f ∈ G.touch (G.ends e), μ (G.coupling s t e f)) + μ (G.coCost s t e)| ≤ 582000000*u := by
  have he : e ∈ G.touch (G.ends e) := by simp
  rw [← add_sum_erase _ _ he,add_right_comm]
  refine (abs_add_le _ _).trans ((add_le_add (G.matched_error (s := s) h hu hc ht' e)
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun f hf =>
      G.different_error (s := s) h hu hc ht' (mem_erase.mp hf).1))).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  have hd : (((G.touch (G.ends e)).erase e).card : ℝ) ≤ 140 :=
    (Nat.cast_le.mpr card_erase_le).trans (G.touch_two e)
  linarith only [hu,mul_le_mul_of_nonneg_right hd hu]

theorem matching_sum (hs : s.card ≤ 64) :
    |μ (lie (G.pole t) (lie G.hopping (G.bend s))) + ∑ e, μ (G.coCost s t e)| ≤
      2700000000000*u := by
  have ht : (∑ e ∈ G.touch s, μ (G.coCost s t e)) = ∑ e, μ (G.coCost s t e) :=
    sum_subset (subset_univ _) fun e _ he => by rw [G.coCost_on s t he,map_zero]
  rw [G.coupling_sum,map_sum,← ht,← sum_add_distrib]
  simp only [map_sum]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun e _ =>
    G.one_matching (s := s) h hu hc ht' e).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  linarith only [hu,mul_le_mul_of_nonneg_right (G.edge_cap hs) hu]

end Net
end Lattice
end Plaquette
