module

public import Plaquette.Sandwich
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The remaining high-sector bonds are absorbed by the local gap.
This comparison holds in every normalized state. -/
@[expose] public section
noncomputable section
open Matrix Finset NormedSpace
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


variable {κ : Type} [Fintype κ] [DecidableEq κ]

def twistLaw (μ : Sq κ →ₗ[ℝ] ℝ) (U : Sq κ) : Sq κ →ₗ[ℝ] ℝ where
  toFun A := μ (U * A * Uᵀ)
  map_add' A B := by simp only [mul_add,add_mul,map_add]
  map_smul' r X := by simp only [Matrix.mul_smul,Matrix.smul_mul,map_smul,RingHom.id_apply]

theorem Law.unitary {μ : Sq κ →ₗ[ℝ] ℝ} (h : Law μ) {U : Sq κ} (hu : U * Uᵀ = 1) :
    Law (twistLaw μ U) where
  one := by change μ (U * 1 * Uᵀ) = 1; rw [mul_one,hu,h.one]
  tr := by
    intro X
    change μ (U * Xᵀ * Uᵀ) = μ (U * X * Uᵀ)
    rw [← h.tr,transpose_mul,transpose_mul,transpose_transpose,transpose_transpose,
      Matrix.mul_assoc]
  pos := by
    intro X hx
    change 0 ≤ μ (U * X * Uᵀ)
    apply h.pos
    intro y
    rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec y U,← mulVec_transpose]
    exact hx _

def rotated (μ : Sq κ →ₗ[ℝ] ℝ) (S : Sq κ) (g : ℝ) := twistLaw μ (exp (g • S))

theorem Law.rotated {μ : Sq κ →ₗ[ℝ] ℝ} (h : Law μ) {S : Sq κ} (hs : Sᵀ = -S) (g : ℝ) :
    Law (rotated μ S g) := by
  have ht := (rot_orth hs (-g)).2
  rw [neg_neg,(rot_orth hs g).1] at ht
  exact h.unitary ht

theorem rotated_apply (μ : Sq κ →ₗ[ℝ] ℝ) {S : Sq κ} (hs : Sᵀ = -S) (g : ℝ) (A : Sq κ) :
    rotated μ S g A = μ (rot S g A) := by
  rw [rot,(rot_orth hs g).1]
  rfl


namespace Net
variable {I E : Type} [DecidableEq I]
    [Fintype E] (G : Net κ I E)


variable {μ : Sq κ →ₗ[ℝ] ℝ}

theorem q_pair (h : Law μ) (e : E) :
    μ (1-G.P e) ≤ μ (G.l e).Q + μ (G.r e).Q :=
  h.proj_union (G.l e).P_proj (G.r e).P_proj ((G.apart e).left sieve_even sieve)

theorem R_cost (h : Law μ) (e : E) :
    |μ (G.R e)| ≤ 48 * (μ (G.l e).Q + μ (G.r e).Q) := by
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
    |μ G.remainder| ≤ 3360 * ∑ i, μ (G.site i).Q := by
  rw [remainder,map_sum]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun e _ => G.R_cost h e).trans ?_)
  rw [← Finset.mul_sum,G.incidence (fun i => μ (G.site i).Q),Finset.mul_sum,Finset.mul_sum]
  apply sum_le_sum
  intro i _
  have he : ((G.starAt i).card : ℝ) ≤ 70 := by exact_mod_cast G.star_cap i
  linarith only [mul_le_mul_of_nonneg_right he (h.proj_le (G.site i).Q_proj).2]

theorem gap_sum (h : Law μ) :
    edgeGap * ∑ i, μ (G.site i).Q ≤ μ G.initial := by
  rw [initial,map_sum,Finset.mul_sum]
  apply sum_le_sum
  intro i _
  rw [← smul_eq_mul edgeGap,← map_smul]
  apply h.mono
  intro x
  rw [smul_mulVec,dotProduct_smul,smul_eq_mul]
  exact (G.site i).gap _

theorem reserve_nonneg (h : Law μ) {g : ℝ} (hg : 0 ≤ g) (hi : g ≤ 10^(-18:ℤ)) :
    0 ≤ μ (G.reserve g) := by
  have hu : 3360 * g ≤ edgeGap := by norm_num [edgeGap] at *; linarith
  have he := (abs_le.mp (G.total_R h)).1
  rw [reserve,map_add,map_smul,smul_eq_mul]
  linarith only [G.gap_sum h,mul_le_mul_of_nonneg_left he hg,
    mul_le_mul_of_nonneg_right hu (sum_nonneg (s := univ)
      (fun i _ => (h.proj_le (G.site i).Q_proj).2))]

end Net
end Lattice
end Plaquette
