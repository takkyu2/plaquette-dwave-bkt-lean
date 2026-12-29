module

public import Plaquette.FabricCalm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! Uniform bounds for the mixed and cubic terms of the weighted second moment. -/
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

theorem mixed_norm {B : Sq κ} (hp : ∀ i, |p i| ≤ 1) (e : E) (hb : G.On (G.ends e) B) :
    ‖lie (G.bend p) (lie B (G.pole p))‖ ≤ 2000000*‖B‖ := by
  have hl := (hb.inner_pole p).bend_norm hp
  have hr := hb.inner_norm hp
  rw [ends_card,Nat.cast_ofNat] at hl hr
  linarith only [hl,hr,norm_nonneg B]

include h hu hc hp in
theorem mixed (e : E) :
    |μ (lie (G.bend p) (lie (F.residualBond e) (G.pole p)))| ≤
      800000000*u + 2000000*10^(-30:ℤ) := by
  have hr := (h.tail_miss (G.P_proj e) (residual_off p e)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (G.pair_cold h hu hc e) (by norm_num : (0:ℝ) ≤ 2))
      ((mixed_norm hp _ (G.on_R e)).trans (mul_le_mul_of_nonneg_left (G.R_norm e)
        (by norm_num))) (norm_nonneg _) (by positivity))
  have hd := (h.bound _).trans ((mixed_norm hp _ (F.diff_on e)).trans
    (mul_le_mul_of_nonneg_left (F.small_diff e) (by norm_num)))
  rw [residualBond,lie_both,lie_add,map_add]
  exact (abs_add_le _ _).trans ((add_le_add hr hd).trans (by linarith only [hu]))

omit [Fintype I] in
theorem touches (e : E) : ((G.touch (G.ends e)).card:ℝ) ≤ 140 := by
  have ht := G.touch_cap (G.ends e)
  rw [G.ends_card] at ht
  exact_mod_cast ht

omit [DecidableEq E] in
theorem hop_local (p : I → ℝ) (e : E) :
    lie (∑ f, F.hop f) (G.pushEdge p e) =
      ∑ f ∈ G.touch (G.ends e), lie (F.hop f) (G.pushEdge p e) := by
  rw [lie_first]
  apply Eq.symm
  apply sum_subset (subset_univ _)
  intro f _ hf
  have hd := F.diff_comm (G.on_push p e) hf
  have hq := hd.add_left ((G.on_push p e).block hf).1
  rw [diff,sub_add_cancel] at hq
  exact lie_eq_zero hq

include hp in
theorem cubic (e : E) :
    ‖lie (G.bend p) (lie (∑ f, F.hop f) (G.pushEdge p e))‖ ≤ 10^15 := by
  have hh (f : E) : ‖lie (G.bend p) (lie (F.hop f) (G.pushEdge p e))‖ ≤ 10^12 := by
    refine (((F.near f).bracket (G.on_push p e)).bend_norm hp).trans ?_
    exact (mul_le_mul (mul_le_mul_of_nonneg_right (pair_card _ _) (by norm_num))
      (bracket_norm (F.hop_norm f) (G.push_norm hp e)) (norm_nonneg _)
      (by norm_num)).trans (by norm_num)
  rw [F.hop_local,lie_last]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun f _ => hh f).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  linarith only [touches (G:=G) e]


end Transfer

end Fabric
end Mol
end Plaquette
