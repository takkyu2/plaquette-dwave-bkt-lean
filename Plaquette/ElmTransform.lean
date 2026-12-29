module

public import Plaquette.ElmSum

/-! The pair density as a map from a creation operator to another creation operator. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
open Matrix Tensor Plaquette.Lattice
namespace Elm

variable {J : Type} [Fintype J] [DecidableEq J]
  {A : Sq J} {x y : J → ℝ} {e c : ℝ}

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X]
  {μ : Op I →ₗ[ℝ] ℝ} {B H : Op I} {v : X → Bool → I}

def transform (μ : Op I →ₗ[ℝ] ℝ) (B : Op I) :=
  ∑ i, ∑ j, μ (duo i j * Bᵀ) • duo i j

variable (p : I × I → Prop) [DecidablePred p]

theorem transport (hp : Orients p) (μ : Op I →ₗ[ℝ] ℝ) (z : {ij // p ij} → ℝ) :
    (2:ℝ) • combine (make p) (pairDensity μ (make p) *ᵥ z) =
      transform μ (combine (make p) z) := by
  have he (i : {ij // p ij}) :
      (pairDensity μ (make p) *ᵥ z) i = μ (make p i * (combine (make p) z)ᵀ) := by
    simp only [mulVec,dotProduct,pairDensity,of_apply,combine,transpose_sum,transpose_smul,
      Matrix.mul_sum,mul_smul_comm,map_sum,map_smul,smul_eq_mul,mul_comm]
  conv_lhs => rhs; unfold combine
  simp only [he]
  refine twice p hp (fun i j => μ (duo i j * (combine (make p) z)ᵀ) • duo i j) ?_ ?_
  · intro i
    simp [self]
  intro i j
  rw [swap i j,neg_mul,map_neg,neg_smul,smul_neg,neg_neg]

omit [DecidableEq J] in
theorem overlap (μ : Op I →ₗ[ℝ] ℝ) (F : J → Op I) (x y : J → ℝ) :
    μ (combine F x * (combine F y)ᵀ) = x ⬝ᵥ pairDensity μ F *ᵥ y := by
  simp only [combine,transpose_sum,transpose_smul,Matrix.sum_mul,
    smul_mul_assoc,mul_smul_comm,map_sum,map_smul,smul_eq_mul,mulVec,dotProduct,
    pairDensity,of_apply,Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [DecidableEq J] [Fintype I] [DecidableEq I] in
theorem combine_sub (F : J → Op I) (x y : J → ℝ) :
    combine F (x-y) = combine F x - combine F y := by
  simp only [combine,Pi.sub_apply,sub_smul,sum_sub_distrib]

omit [DecidableEq J] [Fintype I] [DecidableEq I] in
theorem combine_scale (F : J → Op I) (r : ℝ) (x : J → ℝ) :
    combine F (r • x) = r • combine F x := by
  simp only [combine,Pi.smul_apply,smul_eq_mul,smul_smul,Finset.smul_sum]

end Elm
end Plaquette
