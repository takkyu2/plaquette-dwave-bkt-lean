module

public import Plaquette.TiltStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Remove any set of scalar labels at a cost in the logarithm proportional to its absolute mass. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Polymer
open scoped Classical


variable {α : Type} [DecidableEq α] {A B D : Finset α} {G : Contact α}
    {w u : α → ℂ} {d : α → ℝ} {x : α}

theorem small_log {z : ℂ} {p : ℝ} (hz : ‖z-1‖ ≤ 2*p) (hp : p ≤ 1/16) :
    ‖Complex.log z‖ ≤ 4*p := by
  have he := Complex.norm_log_one_add_le (z:=z-1) (by linarith)
  rw [show 1+(z-1)=z by ring] at he
  have h₁ : (1-‖z-1‖)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    linarith
  have hh := mul_le_mul_of_nonneg_left h₁ (sq_nonneg ‖z-1‖)
  nlinarith [norm_nonneg (z-1)]

variable (h : Sparse G d D) (hw : ∀ x ∈ D, ‖w x‖ ≤ d x)
include h hw

theorem Sparse.erase_log (ha : A ⊆ D) (hx : x ∈ A) :
    ∃ z : ℂ, gas G w A = Complex.exp z * gas G w (A.erase x) ∧ ‖z‖ ≤ 4*d x := by
  have hh := h.nonzero hw ha
  have hn := h.nonzero hw ((erase_subset x _).trans ha)
  exact ⟨Complex.log (gas G w A/gas G w (A.erase x)),by rw [Complex.exp_log (div_ne_zero hh hn),div_mul_cancel₀ _ hn],
    small_log (h.insert_norm hw ha hx) (h.point (ha hx))⟩

theorem Sparse.remove_log (ha : A ⊆ D) (hb : B ⊆ A) :
    ∃ z : ℂ, gas G w A = Complex.exp z * gas G w (A\B) ∧ ‖z‖ ≤ 4*∑ x ∈ B, d x := by
  induction B using Finset.induction_on generalizing A with
  | empty => exact ⟨0,by simp,by simp⟩
  | @insert x B hx ih =>
    have ha' := (erase_subset x _).trans ha
    obtain ⟨z,hz,hz'⟩ := h.erase_log hw ha (hb (mem_insert_self ..))
    obtain ⟨y,hy,hy'⟩ := ih ha' (by
      intro b he
      exact mem_erase.mpr ⟨fun h => hx (h ▸ he),hb (mem_insert_of_mem he)⟩)
    refine ⟨z+y,?_,?_⟩
    · have ee : A\insert x B = A.erase x \ B := by ext; simp [and_assoc,and_left_comm]
      rw [ee,Complex.exp_add,mul_assoc,← hy,hz]
    rw [sum_insert hx,mul_add]
    exact (norm_add_le ..).trans (add_le_add hz' hy')

end Polymer
end Plaquette
