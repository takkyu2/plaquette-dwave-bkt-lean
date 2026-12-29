module

public import Plaquette.FabricCross
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! Each paid hop can match one incident edge. The cost of all other choices is uniform per edge. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven Matrix.Norms.L2Operator
open Matrix Tensor Plaquette.Lattice
open Mol.Cellar

namespace Fabric
variable {κ I E : Type} [Fintype κ] [DecidableEq κ] [DecidableEq I]
    [Fintype E] (G : Fabric κ I E)

namespace Transfer
variable {G} (F : G.Transfer)

variable [Fintype I] [DecidableEq E]
variable {p : I → ℝ} {μ : Sq κ →ₗ[ℝ] ℝ} {u : ℝ} (h : Law μ)
  (hu : 0 ≤ u) (hc : G.Cold μ u) (hp : ∀ i, |p i| ≤ 1)

include h hu hc hp
theorem one_matching (e : E) :
    |(∑ f ∈ G.touch (G.ends e), μ (G.coupling p e (G.T f))) + μ (G.cost p e)| ≤
      300000000*u := by
  have he : e ∈ G.touch (G.ends e) := by simp
  rw [← add_sum_erase _ _ he,add_right_comm]
  refine (abs_add_le _ _).trans ((add_le_add (matched_error h hu hc hp e)
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun f hf =>
      different_error h hu hc hp (mem_erase.mp hf).1))).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  have hd : (((G.touch (G.ends e)).erase e).card : ℝ) ≤ 140 :=
    (Nat.cast_le.mpr card_erase_le).trans (touches e)
  linarith only [hu,mul_le_mul_of_nonneg_right hd hu]

theorem matching (e : E) :
    |μ (lie (G.pole p) (lie (∑ f, F.hop f) (G.pushEdge p e))) + μ (G.cost p e)| ≤
      300000000*u + 4000000*10^(-30:ℤ) := by
  have ht (f : E) : μ (lie (G.pole p) (lie (F.hop f) (G.pushEdge p e))) =
      μ (G.coupling p e (G.T f)) + μ (G.coupling p e (F.diff f)) := by
    rw [coupling,coupling,diff,lie_diff,lie_sub,map_sub,add_comm,sub_add_cancel]
  have he (f : E) : |μ (G.coupling p e (F.diff f))| ≤ 25600*10^(-30:ℤ) :=
    (h.bound _).trans ((coupling_norm hp e f (F.diff_on f)).trans
      (mul_le_mul_of_nonneg_left (F.small_diff f) (by norm_num)))
  rw [F.hop_local,lie_last,map_sum]
  simp only [ht,sum_add_distrib]
  rw [add_right_comm]
  refine (abs_add_le _ _).trans (add_le_add (one_matching h hu hc hp e) ?_)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun f _ => he f).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  norm_num
  linarith only [touches (G:=G) e]


end Transfer

end Fabric
end Mol
end Plaquette
