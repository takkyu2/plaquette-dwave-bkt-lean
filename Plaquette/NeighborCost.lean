module

public import Plaquette.Virial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module

/-! Rotating one end only. Positivity removes the potentially
large middle term in the double commutator. -/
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


theorem W_form (e : E) (x : κ → ℝ) : 0 ≤ x ⬝ᵥ (G.W e *ᵥ x) := by
  have he := congrArg Matrix.transpose (G.AX e)
  rw [transpose_mul,transpose_mul,(G.P_proj e).symm.eq,(G.A_sym e).eq,(G.T_sym e).eq] at he
  rw [← G.PTX,← he,Matrix.mul_assoc,← mulVec_mulVec,dotProduct_mulVec,
    ← mulVec_transpose,transpose_transpose,← mulVec_mulVec,A,pairH,add_mulVec,dotProduct_add]
  exact add_nonneg ((G.l e).nonneg _) ((G.r e).nonneg _)

theorem W_ends (e : E) {i : I} (hi : i ∈ G.ends e) : (G.site i).P * G.W e = G.W e := by
  have he : (G.site i).P * G.P e = G.P e := by
    rcases (G.at_end e i).mp hi with rfl|rfl
    · exact G.P_left e
    · exact G.P_right e
  rw [← G.PTX,← Matrix.mul_assoc,← Matrix.mul_assoc,he]

theorem W_middle {μ : Sq κ →ₗ[ℝ] ℝ} (h : Law μ) (e : E) (B : Sq κ) :
    0 ≤ μ (Bᵀ * G.W e * B) := by
  apply h.pos
  intro x
  rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose,transpose_transpose]
  exact G.W_form _ _

theorem one_cost (e : E) {i : I} (hi : i ∈ G.ends e) :
    lie (G.east i) (lie (G.east i) (G.W e)) =
      (1/2:ℝ) • G.W e - (2:ℝ) • (G.east i * G.W e * G.east i) := by
  have h₁ : G.east i * G.east i * G.W e = (1/4:ℝ) • G.W e := by
    rw [east,Rep.x_x,Matrix.smul_mul,G.W_ends e hi]
  have h₂ := congrArg Matrix.transpose h₁
  have hx : (G.east i)ᵀ = G.east i := (G.site i).x_tr _
  rw [transpose_mul,transpose_mul,transpose_smul,hx,(G.W_sym e).eq] at h₂
  rw [lie,lie,mul_sub,sub_mul,← Matrix.mul_assoc,h₁,Matrix.mul_assoc (G.W e),h₂,
    ← Matrix.mul_assoc]
  module

theorem out_cost {μ : Sq κ →ₗ[ℝ] ℝ} (h : Law μ) (s : Finset I) (e : E)
    (hp : G.p e ≠ G.q e) (hr : ¬ (G.left e ∈ s ∧ G.right e ∈ s)) :
    μ (G.cost s e) ≤ 57 := by
  by_cases he : e ∈ G.touch s
  · have hs : ∃ i ∈ G.ends e, s ∩ G.ends e = {i} := by
      rcases (G.in_touch _ _).mp he with h'|h'
      · have ht : G.right e ∉ s := fun h => hr ⟨h',h⟩
        exact ⟨G.left e,by simp,by ext i; simp only [mem_inter,at_end,mem_singleton]; grind⟩
      · have ht : G.left e ∉ s := fun h => hr ⟨h,h'⟩
        exact ⟨G.right e,by simp,by ext i; simp only [mem_inter,at_end,mem_singleton]; grind⟩
    obtain ⟨i,hi,hx⟩ := hs
    have hu : μ (G.W e) ≤ 114 := h.cap (reward_cap (G.apart e) hp)
    have hm := G.W_middle h e (G.east i)
    have hw : (G.east i)ᵀ = G.east i := (G.site i).x_tr _
    rw [hw] at hm
    rw [G.cost_local,hx,pole,sum_singleton,G.one_cost e hi,map_sub,map_smul,map_smul,
      smul_eq_mul,smul_eq_mul]
    linarith only [hu,hm]
  · rw [G.cost_on s he,map_zero]; norm_num

end Net
end Lattice
end Plaquette
