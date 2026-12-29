module

public import Plaquette.ElmTransform
import Mathlib.Tactic.Abel

/-! Equivariance of the ordered-pair density under infinitesimal spin rotations. -/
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

open Mirror

theorem shift_duo (a b i j : I) :
    bracket (hop order a b) (duo i j) =
      (if b = i then duo a j else 0) + (if b = j then duo i a else 0) := by
  have he (T U V : Op I) : bracket T (U*V) = (T*U-U*T)*V + U*(T*V-V*T) := by
    simp only [bracket,mul_sub,sub_mul,mul_assoc]
    abel
  rw [duo,he,hop_bracket order order_injective,hop_bracket order order_injective]
  split_ifs <;> simp [duo]

theorem chain (a b : I) (μ : Op I →ₗ[ℝ] ℝ) (B : Op I) :
    bracket (hop order a b) (transform μ B) =
      ∑ i, ∑ j, μ (bracket (hop order b a) (duo i j) * Bᵀ) • duo i j := by
  conv_lhs =>
    rw [bracket,transform]
    simp only [Finset.mul_sum,Finset.sum_mul,smul_mul_assoc,mul_smul_comm,
      ← sum_sub_distrib,← smul_sub]
  have ht (i j : I) :
      hop order a b * duo i j - duo i j * hop order a b = _ := shift_duo a b i j
  simp only [ht,shift_duo,smul_add,add_mul,map_add,add_smul,smul_ite,ite_mul,zero_mul,apply_ite μ,
    map_zero,ite_smul,zero_smul,smul_zero,sum_add_distrib,sum_ite_eq,mem_univ,ite_true]
  congr 1
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  simp

theorem ladder (v : X → Bool → I) (b : Bool) (μ : Op I →ₗ[ℝ] ℝ) (B : Op I) :
    bracket (Nut.L v b) (transform μ B) =
      ∑ i, ∑ j, μ (bracket (Nut.L v (!b)) (duo i j) * Bᵀ) • duo i j := by
  have hs (f : X → Op I) (D : Op I) :
      bracket (∑ k, f k) D = ∑ k, bracket (f k) D := by
    rw [bracket,Finset.sum_mul,Finset.mul_sum,← sum_sub_distrib]
    rfl
  simp only [Nut.L,spinFlip,hs]
  simp only [Bool.not_not,chain,Finset.sum_mul,map_sum,Finset.sum_smul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

end Elm
end Plaquette
