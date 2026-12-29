module

public import Plaquette.FabricFull
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! A transfer error only contributes upon exciting the molecule or rotating the observable. -/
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

variable {μ : Sq κ →ₗ[ℝ] ℝ} {u g : ℝ}

theorem residual (h : Law μ) (hu : 0 ≤ u) (hc : G.Cold μ u) (e : E) :
    |μ (F.diff e)| ≤ 2 * u * 10^(-30:ℤ) := by
  have hx : Real.sqrt (μ (G.exc (G.left e))) ≤ u := Real.sqrt_le_iff.mpr ⟨hu,hc _⟩
  exact (h.tail_miss (G.gate_proj _) (F.diff_clear e)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hx (by norm_num)) (F.small e)
      (norm_nonneg _) (by positivity))

theorem true_cost (h : Law μ) (hg : 0 ≤ g) (hc : G.Cold μ (10000000*g)) :
    |μ (∑ e, F.diff e)| ≤ Fintype.card E * (10^(-20:ℤ) * g) := by
  rw [map_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun e _ => F.residual h (by positivity) hc e)).trans
  rw [sum_const,card_univ,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  norm_num
  linarith

variable [DecidableEq E]

theorem trial_cost (h : Law μ) (hg : 0 ≤ g) (hc : G.Cold μ 0) :
    |rotated μ G.rotation g (∑ e, F.diff e)| ≤ Fintype.card E * (10^(-20:ℤ) * g) := by
  rw [map_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  rw [← card_univ,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro e _
  have hv := F.residual h le_rfl hc e
  rw [mul_zero,zero_mul,abs_nonpos_iff] at hv
  have ht := (h.bound _).trans (rot_speed G.rotation_skew (F.diff e) hg)
  rw [map_sub,hv,sub_zero] at ht
  rw [rotated_apply _ G.rotation_skew]
  apply ht.trans
  apply mul_le_mul_of_nonneg_right _ hg
  have he := (F.diff_on e).speed
  rw [G.ends_card] at he
  have hd : ‖F.diff e‖ ≤ 10^(-30:ℤ) := F.small e
  norm_num at he hd ⊢
  linarith

end Transfer

end Fabric
end Mol
end Plaquette
