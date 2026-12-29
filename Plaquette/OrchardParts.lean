module

public import Plaquette.OrchardStrip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Two fixed removal sets split a scalar ratio into a row, column and common part. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Polymer
namespace Orchard
open scoped Classical

variable {α : Type} [DecidableEq α] {A B D E : Finset α} {G : Contact α}
    {u v w : α → ℂ} {x : α} {K m : ℕ} {δ : ℝ}


def ratio (G : Contact α) (D : Finset α) (w u : α → ℂ) :=
  gas G u D / gas G w D

def common (G : Contact α) (D A B : Finset α) (w : α → ℂ) :=
  gas G w ((D \ A) \ B) / gas G w D

theorem split (hu : live G u D) (hf : ∀ x ∈ D, x ∉ A → x ∉ B → u x = w x) :
    ratio G D w u = up G u A D * up G u B (D \ A) * common G D A B w := by
  have h : gas G w ((D \ A) \ B) = gas G u ((D \ A) \ B) := by
    apply gas_congr
    intro x hx
    obtain ⟨hx,hb⟩ := mem_sdiff.mp hx
    obtain ⟨hx,ha⟩ := mem_sdiff.mp hx
    exact (hf x hx ha hb).symm
  unfold ratio up common
  rw [h]
  have ha := hu.valid (A:=D \ A) sdiff_subset
  have hb := hu.valid (A:=(D \ A) \ B) (sdiff_subset.trans sdiff_subset)
  field_simp

theorem common_le (hw : live G w D) {N : ℕ} (ha : A ⊆ D) (hb : B ⊆ D)
    (hna : A.card ≤ N) (hnb : B.card ≤ N) :
    ‖common G D A B w‖ ≤ Real.exp N * Real.exp N := by
  have h : common G D A B w = quotGas G w A D * quotGas G w B (D \ A) := by
    unfold common quotGas
    have hn := hw.valid (A:=D \ A) sdiff_subset
    field_simp
  rw [h,norm_mul]
  exact mul_le_mul ((hw.bound (Subset.refl _) ha).trans (fee_le hw ha hna))
    ((hw.bound sdiff_subset hb).trans (fee_le hw hb hnb)) (norm_nonneg _) (by positivity)

end Orchard
end Polymer
end Plaquette
