module

public import Plaquette.TideReverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Adjointness of an arbitrary marked infinitesimal step under the complement pairing. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Matrix Tensor Mirror Filter Topology NormedSpace
open scoped Kronecker Matrix.Norms.Operator
namespace Tide
set_option synthInstance.maxSize 4096

variable {I J κ α γ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype κ] [DecidableEq κ]


def flux (κ : Type) [Fintype κ] (o : I → ℕ) : Table κ I →ₗ[ℝ] Table κ I →ₗ[ℝ] Sq κ :=
  LinearMap.mk₂ ℝ (fun X Y => ∑ s, twist o s • ((X s)ᵀ * Y sᶜ))
    (by intros; simp only [Pi.add_apply,transpose_add,add_mul,smul_add,sum_add_distrib])
    (by
      intro c x y
      simp only [Pi.smul_apply,transpose_smul,smul_mul_assoc,smul_comm c,Finset.smul_sum])
    (by intros; simp only [Pi.add_apply,mul_add,smul_add,sum_add_distrib])
    (by
      intro c x y
      simp only [Pi.smul_apply,mul_smul_comm,smul_comm c,Finset.smul_sum])

omit [DecidableEq κ] in
theorem flux_eq (o : I → ℕ) (X Y : Table κ I) :
    flux κ o X Y = ∑ s, twist o s • ((X s)ᵀ * Y sᶜ) := rfl

theorem flux_drive (o : I → ℕ) (H : Sq κ) (F : I → Sq κ) (X Y : Table κ I) :
    flux κ o (driving H o F X) Y =
      flux κ o X (driving Hᵀ o (fun i => (F i)ᵀ) Y) := by
  simp only [flux_eq,drive,transpose_add,transpose_mul,transpose_sum,transpose_smul,
    add_mul,mul_add,Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,smul_add,
    Finset.smul_sum,smul_smul,Matrix.mul_assoc,sum_add_distrib]
  congr 1
  refine transfer _ _ fun s i hi => ?_
  rw [flip_insert _ s i hi,erase_insert hi,compl_insert]

end Tide
end Surface
end Plaquette
