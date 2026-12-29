module

public import Plaquette.ElmTurn
public import Plaquette.ElmLadder
public import Plaquette.ColdState
public import Plaquette.DimerSpecies

/-! The thermal and zero-temperature functionals respect the spin algebra and site permutations. -/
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

open Iris.Solid Mirror Time NormedSpace
open scoped Matrix.Norms.L2Operator

structure Preserves (μ : Op I →ₗ[ℝ] ℝ) (H : Op I) : Prop where
  natural : ∀ p : I ≃ I, moveBy p H = H → ∀ B, μ (moveBy p B) = μ B
  cyclic : ∀ A, Commute A H → ∀ B, μ (A*B) = μ (B*A)

theorem thermal (H : Op I) (β : ℝ) : Preserves (state H β) H where
  natural p hp B := Mol.Dimer.state_conjugate (Wedge.change p order order) hp β B
  cyclic A h B := by
    have ht : Commute A (heat H β) := (h.smul_right (-β)).exp_right
    change (heat H β * (A*B)).trace / _ = (heat H β * (B*A)).trace / _
    rw [← mul_assoc,← ht.eq,mul_assoc,trace_mul_comm A,mul_assoc]

theorem at_zero (h : H.IsSymm) : Preserves (bottom h) H where
  natural p hp B := by
    apply tendsto_nhds_unique (zero_temperature h _)
    simp only [fun β => (thermal H β).natural p hp B]
    exact zero_temperature h B
  cyclic A ha B := by
    apply tendsto_nhds_unique (zero_temperature h _)
    simp only [fun β => (thermal H β).cyclic A ha B]
    exact zero_temperature h _

theorem spin_step (hm : Preserves μ H) (hs : Nut.Scalar v H) (hb : Nut.Scalar v B) :
    Nut.Scalar v (transform μ B) := by
  intro b
  apply sub_eq_zero.mp
  rw [← bracket,ladder]
  have he : Bᵀ * Nut.L v (!b) = Nut.L v (!b) * Bᵀ := by
    have h := congrArg Matrix.transpose (hb b).eq
    rwa [transpose_mul,transpose_mul,Nut.reverse] at h
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  rw [bracket,sub_mul,map_sub,mul_assoc,hm.cyclic _ (hs _),mul_assoc,mul_assoc,he,sub_self,
    zero_smul]

end Elm
end Plaquette
