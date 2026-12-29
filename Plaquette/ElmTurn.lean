module

public import Plaquette.ElmTransform
public import Plaquette.PetalSign

/-! Point-group character is preserved by the pair-density operator. -/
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

open Iris.Solid
variable (p : I ≃ I)

theorem lift_duo (i j : I) : moveBy p (duo i j) = duo (p i) (p j) := by
  rw [duo,map_mul,creation,creation,duo]

theorem carry {ε : ℝ}
    (hm : ∀ A, μ (moveBy p A) = μ A) (hb : moveBy p B = ε • B) :
    moveBy p (transform μ B) = ε • transform μ B := by
  have hc (i j : I) : μ (duo i j * Bᵀ) = ε * μ (duo (p i) (p j) * Bᵀ) := by
    rw [← hm (duo i j * Bᵀ),map_mul,lift_duo,transposeBy,hb,transpose_smul,
      mul_smul_comm,map_smul,smul_eq_mul]
  rw [transform,map_sum,Finset.smul_sum]
  conv_rhs => rw [← Equiv.sum_comp p]
  refine sum_congr rfl fun i _ => ?_
  rw [map_sum,Finset.smul_sum]
  conv_rhs => rw [← Equiv.sum_comp p]
  refine sum_congr rfl fun j _ => ?_
  rw [map_smul,lift_duo,hc,smul_smul]

end Elm
end Plaquette
