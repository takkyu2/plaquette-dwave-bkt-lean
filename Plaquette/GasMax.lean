module

public import Plaquette.BlockFee
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Finite comparison from a maximum over the blocked set. Equality in the supersolution is allowed. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Polymer
open scoped Classical

variable {α : Type} {G : Contact α} {A B D E U V : Finset α} {x y : α}

variable [DecidableEq α] {d : α → ℝ} {w : α → ℂ} {L : Finset α → ℝ}

theorem Sparse.compare (h : Sparse G d D) (hz : L ∅ ≤ 0)
    (hs : ∀ A ⊆ D, ∀ x ∈ A, L A ≤ L (A.erase x) + d x * max (L (A∪hood G D x)) 0)
    (hB : B ⊆ D) : L B ≤ 0 := by
  obtain ⟨A,hA,hmax⟩ := exists_max_image D.powerset (fun V => L V/fee d V)
    ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  let M := L A/fee d A
  have upper (U : Finset α) (hu : U ⊆ D) : L U ≤ M*fee d U :=
    (div_le_iff₀ (fee_pos ..)).mp (hmax U (mem_powerset.mpr hu))
  by_cases hm : M ≤ 0
  · exact (upper _ hB).trans (mul_nonpos_of_nonpos_of_nonneg hm (fee_pos ..).le)
  have hp := not_le.mp hm

  have strict (V : Finset α) (hv : V ⊆ D) : L V < M*fee d V := by
    induction V using Finset.induction_on with
    | empty => exact hz.trans_lt (mul_pos hp (fee_pos ..))
    | @insert x V hx ih =>
      have hi := mem_insert_self x V
      have h₁ := ih ((subset_insert ..).trans hv)
      have h₂ := upper (insert x V ∪ hood G D x) (union_subset hv (filter_subset (G.hit x) D))
      have h₂ := max_le h₂ (mul_pos hp (fee_pos ..)).le
      have h₃ := hs _ hv x hi
      have h₄ := h.erase hv hi
      rw [erase_insert hx] at h₃ h₄
      linarith only [h₁,h₃,mul_le_mul_of_nonneg_left h₂ (h.nonneg x (hv hi)),
        mul_le_mul_of_nonneg_left h₄ hp.le]
  exact False.elim ((strict A (mem_powerset.mp hA)).ne (div_mul_cancel₀ _ (fee_pos ..).ne').symm)

theorem Sparse.upper {F : Finset α → ℝ} (h : Sparse G d D) (hz : 0 ≤ F ∅)
    (hs : ∀ A ⊆ D, ∀ x ∈ A, F A ≤ F (A.erase x) + d x * F (A∪hood G D x))
    (hB : B ⊆ D) : F B ≤ F ∅ * fee d B := by
  refine sub_nonpos.mp (h.compare (L:=fun A => F A - F ∅ * fee d A) (by simp)
    (fun A ha x hx => ?_) hB)
  linarith only [hs _ ha _ hx,mul_le_mul_of_nonneg_left (h.erase ha hx) hz,
    mul_le_mul_of_nonneg_left (le_max_left (F (A∪hood G D x) - F ∅ * fee d (A∪hood G D x)) 0)
      (h.nonneg x (ha hx))]

theorem Sparse.deletion (h : Sparse G d D) (hw : ∀ x ∈ D, ‖w x‖ ≤ d x)
    (hA : A ⊆ D) (hB : B ⊆ D) :
    ‖gas G w (A \ B)‖ ≤ ‖gas G w A‖ * fee d B := by
  have hh := h.upper (B:=B) (F:=fun U => ‖gas G w (A \ U)‖) (norm_nonneg _)
  rw [sdiff_empty] at hh
  refine hh (fun V hv x hx => ?_) hB
  rw [gas_delete hA hx]
  by_cases he : x ∈ A
  · rw [ite_eq_left he]
    have heq (a b : ℂ) : ‖a‖ ≤ ‖a+b‖ + ‖b‖ := by simpa only [add_sub_cancel_right] using norm_sub_le (a+b) b
    refine (heq _ (w x * gas G w (A \ (V∪hood G D x)))).trans ?_
    rw [norm_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (hw x (hv hx)) (norm_nonneg _))
  rw [ite_eq_right he,add_zero]
  exact le_add_of_nonneg_right (mul_nonneg (h.nonneg x (hv hx)) (norm_nonneg _))

theorem Sparse.nonzero (h : Sparse G d D) (hw : ∀ x ∈ D, ‖w x‖ ≤ d x)
    (hA : A ⊆ D) : gas G w A ≠ 0 := by
  intro hz
  have he := h.deletion hw hA hA
  norm_num [hz] at he

end Polymer
end Plaquette
