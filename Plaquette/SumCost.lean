module

public import Plaquette.SpinCost
public import Plaquette.Bundle
public import Plaquette.NeighborCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Spin sum over the complete graph of a molecule. We bound the
cost by the measured transverse moment and keep the sign of the longitudinal variance. -/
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


open Crystal

theorem field_cost {μ : Sq κ →ₗ[ℝ] ℝ} (h : Law μ) (i j : I) :
    |μ (G.up i*(G.site j).P + (G.site i).P*G.up j)| ≤ 1 := by
  exact (h.bound _).trans ((plus_cap
    (product_le (G.site i).z_norm (short (G.site j).P_proj))
    (product_le (short (G.site i).P_proj) (G.site j).z_norm)).trans (by norm_num))

def transverseDiff (μ : Sq κ →ₗ[ℝ] ℝ) (i j : I) := μ (G.east i*G.east j) - μ (G.up i*G.up j)

theorem transverseDiff_sym {μ : Sq κ →ₗ[ℝ] ℝ} (h : Law μ) (i j : I) :
    G.transverseDiff μ i j = G.transverseDiff μ j i := by
  rw [transverseDiff,← h.tr,← h.tr (G.up _ * _)]
  simp only [transverseDiff,east,up,transpose_mul,Rep.x_tr,Rep.z_tr]

theorem transverseDiff_zero (μ : Sq κ →ₗ[ℝ] ℝ) (i : I) : G.transverseDiff μ i i = 0 := by
  rw [transverseDiff,east,up,Rep.x_x,Rep.z_z,sub_self]

theorem cost_inside [Fintype I] [Nonempty κ] (g β : ℝ) (s : Finset I) (e : E)
    (he : G.p e = G.q e) (hl : G.left e ∈ s) (hr : G.right e ∈ s) :
    G.avg g β (G.cost s e) ≤
      2*(jj+zz)*G.transverseDiff (G.avg g β) (G.left e) (G.right e) + 2.6 := by
  rw [G.spin_cost e he hl hr,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    map_add,transverseDiff,G.equal_east g β (G.left e) (G.right e)]
  have ht := (abs_mul ff _).trans_le (mul_le_mul ff_range
    (G.field_cost (G.law g β) (G.left e) (G.right e)) (abs_nonneg _) (by norm_num))
  unfold l r
  linarith only [(abs_le.mp ht).1]

theorem fluct_sum {μ : Sq κ →ₗ[ℝ] ℝ} (h : Law μ) (b : Fin 64 → I) :
    2 * (∑ k : Pair 64, G.transverseDiff μ (b k.val.1) (b k.val.2)) ≤
      μ ((∑ i, G.east (b i)) * ∑ i, G.east (b i)) := by
  have he := twice_sum (fun i j => G.transverseDiff μ (b i) (b j))
    (fun _ _ => G.transverseDiff_sym h _ _)
  simp only [transverseDiff_zero,sum_const_zero,add_zero] at he
  rw [he]
  have ht := h.square (∑ i, G.up (b i))
  rw [show (∑ i, G.up (b i))ᵀ = ∑ i, G.up (b i) from by simp only [up,transpose_sum,Rep.z_tr]] at ht
  rw [Matrix.sum_mul] at ht ⊢
  simp only [Matrix.mul_sum,map_sum,transverseDiff,sum_sub_distrib] at ht ⊢
  exact sub_le_self _ ht

theorem cost_sum {μ : Sq κ →ₗ[ℝ] ℝ} (h : Law μ) (b : Fin 64 → I) (F : Pair 64 → ℝ)
    (hf : ∀ k, F k ≤ 2*(jj+zz)*G.transverseDiff μ (b k.val.1) (b k.val.2) + 2.6) :
    (∑ k, F k) ≤ 158 * μ ((∑ i, G.east (b i)) * ∑ i, G.east (b i)) + 5242 := by
  refine (sum_le_sum fun k _ => hf k).trans ?_
  rw [sum_add_distrib,← Finset.mul_sum,sum_const,card_univ,nsmul_eq_mul,pair_size]
  have ht := h.square (∑ i, G.east (b i))
  rw [show (∑ i, G.east (b i))ᵀ = ∑ i, G.east (b i) from by simp only [east,transpose_sum,Rep.x_tr]] at ht
  have ha : 0 ≤ jj + zz := by linarith only [jj_range.1,zz_range.1]
  have hb : jj + zz ≤ 158 := by linarith only [jj_range.2,zz_range.2]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left (G.fluct_sum h b) ha,mul_le_mul_of_nonneg_right hb ht]

end Net
end Lattice
end Plaquette
