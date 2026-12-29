module

public import Plaquette.GroveSkew
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Iterate the quadratic bound using commutation only between distinct labels. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Matrix Tensor Mirror Filter Topology
open scoped Kronecker Matrix.Norms.L2Operator
namespace Grove
set_option synthInstance.maxSize 4096

variable {I J κ C α : Type} [DecidableEq I] [DecidableEq J]
    [Fintype κ] [DecidableEq κ] [Fintype C] [DecidableEq C]

variable [Fintype I] [Fintype J] {τ : Type} [Fintype τ] [DecidableEq τ]

omit [Fintype J]
variable {A : J → CM κ} {x y : Fock J → κ → ℂ}

theorem chain [Nonempty κ]
    (hc : ∀ i j, i ≠ j → Commute (A i) (A j))
    (hd : ∀ i j, i ≠ j → Commute (A i)ᴴ (A j))
    (hx : ∀ i s, i ∉ s → x (insert i s) = (1+A i) *ᵥ x s)
    (hy : ∀ i s, i ∉ s → y (insert i s) = (1-A i) *ᵥ y s)
    (s : Fock J) (B : CM κ) (hb : ∀ j ∈ s, Commute B (A j)) :
    ∃ T : CM κ, ‖T‖ ≤ ‖B‖ * Real.exp (3 * ∑ i ∈ s, ‖A i‖^2) ∧
      (B *ᵥ x s) ⬝ᵥ star (y s) = (T *ᵥ x ∅) ⬝ᵥ star (y ∅) := by
  induction s using Finset.induction_on generalizing B with
  | empty => exact ⟨B,by simp,rfl⟩
  | @insert i s hi ih =>
    let D := (1-A i)ᴴ * (1+A i)
    have hu : ∀ j ∈ s, Commute (D*B) (A j) := by
      intro j hj
      have hne : i ≠ j := by rintro rfl; contradiction
      unfold D
      rw [conjTranspose_sub,conjTranspose_one]
      exact (((Commute.one_left _).sub_left (hd i j hne)).mul_left
        ((Commute.one_left _).add_left (hc i j hne))).mul_left (hb j (mem_insert_of_mem hj))
    obtain ⟨T,ht,he⟩ := ih (D*B) hu
    refine ⟨T,ht.trans ?_,?_⟩
    · refine (mul_le_mul_of_nonneg_right ((norm_mul_le D B).trans
        (mul_le_mul_of_nonneg_right (quadratic_bound _) (norm_nonneg _))) (Real.exp_pos _).le).trans ?_
      rw [Finset.sum_insert hi,mul_add,Real.exp_add]
      exact le_of_eq (by ring)
    rw [hx i s hi,hy i s hi,← he,star_mulVec,mulVec_mulVec,
      (show B*(1+A i) = (1+A i)*B from ((Commute.one_right B).add_right
        (hb i (mem_insert_self _ _))).eq),dotProduct_comm,← dotProduct_mulVec,
      dotProduct_comm,mulVec_mulVec]
    simp only [D,mul_assoc]

end Grove
end Surface
end Plaquette
