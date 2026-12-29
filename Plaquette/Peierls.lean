module

public import Plaquette.Laws
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! An elementary entropy bound from the scalar exponential tangent.
The trial may have support in an arbitrary subspace. -/
@[expose] public section
noncomputable section
open Matrix Finset NormedSpace
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


variable {κ : Type} [Fintype κ] [DecidableEq κ]

theorem diagonal_cap {K : Sq κ} (hK : K.IsSymm) {c : ℝ}
    (hc : ∀ i, level hK i ≤ c) (x : κ → ℝ) : x ⬝ᵥ (K *ᵥ x) ≤ c * (x ⬝ᵥ x) := by
  let y := (Q hK)ᵀ *ᵥ x
  have h : Q hK *ᵥ y = x := by unfold y; rw [mulVec_mulVec,unitR,one_mulVec]
  have he : y ⬝ᵥ (fourier hK K *ᵥ y) = x ⬝ᵥ (K *ᵥ x) := by
    rw [fourier,act,transpose_transpose,← mulVec_mulVec,h,← mulVec_mulVec,dotProduct_mulVec,
      ← mulVec_transpose,transpose_transpose,h]
  have hn : x ⬝ᵥ x = y ⬝ᵥ y := by
    rw [← h,dotProduct_mulVec,← mulVec_transpose,mulVec_mulVec,unitL,one_mulVec]
  rw [← he,hn,fourier_base,dotProduct,dotProduct,Finset.mul_sum]
  exact sum_le_sum fun i _ => by
    rw [mulVec_diagonal,mul_left_comm]
    exact mul_le_mul_of_nonneg_right (hc i) (mul_self_nonneg _)

theorem score_cap [Nonempty κ] {K : Sq κ} (hK : K.IsSymm) {μ : Sq κ →ₗ[ℝ] ℝ}
    (hm : Law μ) : Real.exp (μ K) ≤ (exp K).trace := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ (level hK) univ_nonempty
  have hh := hm.cap (diagonal_cap hK fun j => hi j (mem_univ _))
  rw [← trace_fourier hK,fourier_exp,trace_diagonal]
  exact (Real.exp_le_exp.mpr hh).trans (single_le_sum (fun _ _ => (Real.exp_pos _).le) (mem_univ i))

theorem entropy_point (a b : ℝ) :
    a * Real.exp b + Real.exp b ≤ Real.exp a + Real.exp b * b := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a-b)) (Real.exp_pos b).le
  rw [← Real.exp_add,show b + (a-b) = a by ring] at h
  linarith

theorem entropy_trial [Nonempty κ] {K : Sq κ} (hK : K.IsSymm) {μ : Sq κ →ₗ[ℝ] ℝ}
    (hm : Law μ) {c : ℝ} (hc : (Fintype.card κ : ℝ) ≤ Real.exp c) :
    μ K - c ≤ Gibbs.avg K K := by
  have h : Fintype.card κ * Real.exp (μ K - c) ≤ (exp K).trace := by
    apply le_trans (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le)
    rw [← Real.exp_add,show c+(μ K-c) = μ K by ring]
    exact score_cap hK hm
  have he := sum_le_sum (s := univ) (fun i _ => entropy_point (μ K - c) (level hK i))
  rw [sum_add_distrib,sum_add_distrib,← Finset.mul_sum,sum_const,card_univ,nsmul_eq_mul] at he
  change _ ≤ (exp K * K).trace / (exp K).trace
  rw [le_div_iff₀ (exp_trace_pos hK),trace_weighted hK,fourier_base]
  have hz : (exp K).trace = ∑ i, Real.exp (level hK i) := by
    rw [← trace_fourier hK,fourier_exp,trace_diagonal]
  rw [hz] at h ⊢
  simp only [diagonal_apply_eq]
  linarith only [h,he]

theorem energy_trial [Nonempty κ] {H : Sq κ} (hH : H.IsSymm) {μ : Sq κ →ₗ[ℝ] ℝ}
    (hm : Law μ) {c : ℝ} (hc : (Fintype.card κ : ℝ) ≤ Real.exp c) (β : ℝ) :
    β * Gibbs.avg ((-β) • H) H ≤ β * μ H + c := by
  have he := entropy_trial (hH.smul (-β)) hm hc
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul] at he
  linarith only [he]

end Lattice
end Plaquette
