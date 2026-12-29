module

public import Plaquette.Region
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Collapse the crossed residuals into one error per pair. Only the first pair's gate is needed. -/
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
theorem first_order : (∑ i, G.T i) + lie G.shift (G.base A) = ∑ i, G.R i := by
  rw [Terms.shift,lie_first,← sum_add_distrib]
  simp only [h.first,Terms.R,sub_eq_add_neg]

omit [DecidableEq E] in
theorem middle : (∑ i, G.T i) + (1/2:ℝ) • lie G.shift (G.base A) = ∑ i, G.Y i := by
  rw [Terms.shift,lie_first,Finset.smul_sum,← sum_add_distrib]
  simp only [h.first,smul_neg,Terms.Y,sub_eq_add_neg]

omit [DecidableEq E] in
theorem second_order : (∑ i, G.level i) +
    lie G.shift ((∑ i, G.T i) + (1/2:ℝ) • lie G.shift (G.base A)) =
      (∑ i, G.low i) + ∑ i, G.W i := by
  rw [h.middle,Terms.shift,lie_first]
  simp only [Terms.level,Terms.W,sum_add_distrib,add_assoc]

omit [DecidableEq E] in
theorem no_first (i : E) : (1-G.P i)*G.R i*(1-G.P i) = G.R i := by
  rw [sub_mul,(h.clears i).1,sub_zero,one_mul,mul_sub,(h.clears i).2,mul_one,sub_zero]

omit [DecidableEq E] in
theorem no_second (i : E) : G.P i * G.W i * G.P i = 0 := by
  rw [Terms.W,lie_last,mul_add,add_mul,Finset.mul_sum,Finset.sum_mul,
    sum_eq_single_of_mem i (mem_univ _) (fun j _ hj => h.off i j (Ne.symm hj)),
    ← add_mul,← mul_add]
  exact h.diag i

theorem local_second (i : E) :
    G.W i = G.rest i + ∑ j ∈ contact s i, lie (G.Z i) (G.Y j) := by
  rw [Terms.W,lie_last]
  exact congrArg _ (sum_subset (subset_univ _) fun j _ hj =>
    lie_eq_zero (h.distant _ _ (not_near.mp hj)).2.2.1).symm

omit [DecidableEq E] in
theorem first_cost (i : E) : ‖G.R i‖ ≤ 2*M := by
  rw [two_mul]
  exact minus_cap (h.size i).2.1 (h.size i).2.2.1

omit [DecidableEq E] in
theorem mid_cost (i : E) : ‖G.Y i‖ ≤ 2*M := by
  have ht := (h.size i).2.2.1
  rw [two_mul]
  refine minus_cap (h.size i).2.1 ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  linarith only [ht,h.pos]

def fee (d : ℕ) (M : ℝ) := M + ((2*d:ℕ):ℝ)*(2*M*(2*M))

omit [DecidableEq E] in
theorem fee_nn : 0 ≤ fee d M := by have := h.pos;unfold fee;positivity

theorem second_cost (i : E) : ‖G.W i‖ ≤ fee d M := by
  rw [h.local_second,fee]
  refine plus_cap (h.size i).2.2.2.2.1 ?_
  refine (norm_sum_le _ _).trans ((sum_le_sum fun j _ => (lie_norm ..).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (h.size i).1 (by norm_num)) (h.mid_cost j)
      (norm_nonneg _) (by linarith [h.pos]))).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h.near i)) (mul_self_nonneg _)

end Control

end Beads.Region
end Plaquette
