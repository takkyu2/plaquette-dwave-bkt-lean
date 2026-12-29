module

public import Plaquette.FabricRotate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! The part that is already excited can be absorbed into the molecular gap in any state. -/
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

variable {μ : Sq κ →ₗ[ℝ] ℝ}

theorem q_pair (h : Law μ) (e : E) :
    μ (1-G.P e) ≤ μ (G.exc (G.left e)) + μ (G.exc (G.right e)) :=
  h.proj_union (G.gate_proj (G.left e)) (G.gate_proj (G.right e)) ((G.apart e).left (Duo.low_pass _) (Mol.low _))

theorem R_cost (h : Law μ) (e : E) :
    |μ (G.R e)| ≤ 96 * (μ (G.exc (G.left e)) + μ (G.exc (G.right e))) := by
  apply (h.tail_self (G.P_proj e).compl (G.RQ e)).trans
  rw [mul_comm]
  exact mul_le_mul (G.R_norm e) (G.q_pair h e) (h.proj_le (G.P_proj e).compl).2 (by norm_num)

variable [Fintype I]

theorem incidence (f : I → ℝ) :
    ∑ e, (f (G.left e) + f (G.right e)) = ∑ i, (G.starAt i).card * f i := by
  calc
    _ = ∑ e, ∑ i ∈ G.ends e, f i := sum_congr rfl fun e _ => (sum_pair (G.diff e)).symm
    _ = ∑ e, ∑ i, if i ∈ G.ends e then f i else 0 := by
      simp only [← sum_filter,filter_mem_eq_inter,univ_inter]
    _ = _ := by
      rw [sum_comm]
      simp only [← sum_filter,sum_const,nsmul_eq_mul,starAt]

include G in
theorem edge_count : (Fintype.card E : ℝ) ≤ (Fintype.card I : ℝ) * 35 := by
  have he := G.incidence (fun _ => 1)
  have hh : (∑ i, ((G.starAt i).card : ℝ) * 1) ≤ (Fintype.card I:ℝ)*70 := by
    simpa using (sum_le_sum (s := univ) (fun i _ =>
      (show ((G.starAt i).card : ℝ) ≤ 70 by exact_mod_cast G.star_cap i)))
  rw [← he] at hh
  simp only [sum_const,card_univ,nsmul_eq_mul] at hh
  linarith

theorem total_R (h : Law μ) :
    |μ G.remainder| ≤ 6720 * ∑ i, μ (G.exc i) := by
  rw [remainder,map_sum]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun e _ => G.R_cost h e).trans ?_)
  rw [← Finset.mul_sum,G.incidence (fun i => μ (G.exc i)),Finset.mul_sum,Finset.mul_sum]
  apply sum_le_sum
  intro i _
  have he : ((G.starAt i).card : ℝ) ≤ 70 := by exact_mod_cast G.star_cap i
  linarith only [mul_le_mul_of_nonneg_right he (h.proj_le (G.exc_proj i)).2]

theorem gap_sum (h : Law μ) :
    Mol.gap * ∑ i, μ (G.exc i) ≤ μ G.initial := by
  rw [initial,map_sum,Finset.mul_sum]
  apply sum_le_sum
  intro i _
  exact Cellar.unit_gap (self_match G.lvl) (G.site i) h

theorem reserve_nonneg (h : Law μ) {g : ℝ} (hg : 0 ≤ g) (hi : g ≤ 10^(-60:ℤ)) :
    0 ≤ μ (G.reserve g) := by
  have hu : 6720 * g ≤ Mol.gap := by norm_num [Mol.gap] at *; linarith
  have he := (abs_le.mp (G.total_R h)).1
  rw [reserve,map_add,map_smul,smul_eq_mul]
  linarith only [G.gap_sum h,mul_le_mul_of_nonneg_left he hg,
    mul_le_mul_of_nonneg_right hu (sum_nonneg (s := univ)
      (fun i _ => (h.proj_le (G.exc_proj i)).2))]

end Fabric
end Mol
end Plaquette
