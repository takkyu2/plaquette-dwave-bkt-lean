module

public import Plaquette.RotateTaylor
public import Plaquette.Tails
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! A normalized-state estimate for the suppressed first- and second-order terms. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Beads
open Tensor Plaquette.Lattice NormedSpace

variable {κ : Type} [Fintype κ] [DecidableEq κ]

variable {I L : Type} [Fintype I] [Fintype L] {μ : Sq κ →ₗ[ℝ] ℝ}
    {A B : Sq κ} {g m : ℝ}

theorem in_gap (hl : Law μ) (hg : 0 ≤ g) {P : Sq κ} (hp : Projection P)
    (ha : (1-P)*A*(1-P) = A) :
    -(g * (‖A‖ * μ (1-P))) ≤ g * μ A := by
  have he := (abs_le.mp (hl.tail_self hp.compl ha)).1
  rw [mul_comm ‖A‖,← mul_neg]
  exact mul_le_mul_of_nonneg_left he hg

theorem cross_gap (hl : Law μ) (hg : 0 ≤ g) {P : Sq κ} (hp : Projection P)
    (hb : P*B*P = 0) :
    -(g * (‖B‖ * μ (1-P))) - g^3 * ‖B‖ ≤ g^2 * μ B := by
  have he := (abs_le.mp (hl.tail_miss hp hb)).1
  have hh := hl.proj_le hp.compl
  have ht := mul_nonneg (mul_nonneg hg (norm_nonneg B)) (sq_nonneg (Real.sqrt (μ (1-P)) - g))
  rw [sub_sq,Real.sq_sqrt hh.2] at ht
  linarith only [ht,mul_le_mul_of_nonneg_left he (sq_nonneg g)]

def expense (μ : Sq κ →ₗ[ℝ] ℝ) (P Z : I → Sq κ) : ℝ :=
  ∑ i, ‖Z i‖ * μ (1-P i)

theorem absorb (hl : Law μ) (hg : 0 ≤ g)
    {P R : I → Sq κ} {U W : L → Sq κ}
    (hp : ∀ i, Projection (P i)) (hu : ∀ i, Projection (U i))
    (hr : ∀ i, (1-P i)*R i*(1-P i) = R i) (hw : ∀ i, U i*W i*U i = 0)
    (hs : g * (expense μ P R + expense μ U W) ≤ μ A) :
    -(g^3 * ∑ i, ‖W i‖) ≤ μ (A + g • (∑ i, R i) + g^2 • (B + ∑ i, W i)) - g^2 * μ B := by
  have h₁ := sum_le_sum (s:=univ) fun i _ => in_gap hl hg (hp i) (hr i)
  have h₂ := sum_le_sum (s:=univ) fun i _ => cross_gap hl hg (hu i) (hw i)
  rw [sum_neg_distrib,← Finset.mul_sum,← Finset.mul_sum] at h₁
  rw [sum_sub_distrib,sum_neg_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum] at h₂
  unfold expense at hs
  simp only [map_add,map_smul,smul_eq_mul,map_sum]
  linarith only [hs,h₁,h₂]

theorem local_expense {X : Type} [Fintype X] [DecidableEq X]
    (P R : I → Sq κ) (s : I → Finset X) (q : X → ℝ)
    (hn : ∀ x, 0 ≤ q x)
    (ha : ∀ i, μ (1-P i) ≤ ∑ x ∈ s i, q x)
    (hc : ∀ x, (∑ i ∈ univ.filter (fun i => x ∈ s i), ‖R i‖) ≤ m) :
    expense μ P R ≤ m * ∑ x, q x := by
  refine (sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (ha i)
    (norm_nonneg (R i))).trans ?_
  have ht (i : I) : ‖R i‖ * ∑ x ∈ s i, q x = ∑ x, if x ∈ s i then ‖R i‖ * q x else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,Finset.mul_sum]
  simp only [ht]
  rw [sum_comm,Finset.mul_sum]
  apply sum_le_sum
  intro x _
  rw [← sum_filter,← sum_mul]
  exact mul_le_mul_of_nonneg_right (hc x) (hn x)

end Beads
end Plaquette
