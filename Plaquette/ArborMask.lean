module

public import Plaquette.ArborCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Truncating the large odd components preserves the real angular comparison edge by edge. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Arbor
open Filter Topology Harmonic Polymer Seed.Coat Coarse.Choices Veil Angular
open scoped Classical ComplexConjugate
variable {n N M D : ℕ} {a t b c r : ℝ} {F H : Errors n} {A B S T : Part n} {x y z : Site n}
  {j k : Current n} {e f : Bond n} {θ : Bond n → ℝ}

open Cable
def mask (F : Errors n) (A : Part n) (j : Current n) :=
  if Clear (stains j) then F A j else 0

theorem mask_input (hF : Inputs F) : Inputs (mask F) := by
  refine ⟨by simp [mask,stains,empty_clear,hF.1],?_⟩
  intro A B h j k hj hk
  have ha : Apart (near n) (stains j) (stains k) :=
    fun _ he _ hf => h _ (stain_sub hj he) _ (stain_sub hk hf)
  rw [mask,stain_parts h.disjoint hj hk,clear_union ha,hF.2 _ _ h j k hj hk,mask,mask]
  by_cases he : Clear (stains j) <;> by_cases hf : Clear (stains k) <;> simp [he,hf]

theorem stains_cut (h : stains j ⊆ A) : stains (cut A j) = stains j := by
  ext e
  by_cases he : e ∈ A
  · simp [cut,he]
  have hv : e ∉ stains j := fun hx => he (h hx)
  simp only [stain_iff] at hv
  simp [cut,he,not_not.mp hv]

theorem coat_mask (a : ℝ) (F : Errors n) (A : Part n) (j : Current n) (hj : On A j) :
    coat a (mask F) A j = mask (coat a F) A j := by
  rw [mask,coat,coat,ite_sum_zero]
  refine sum_congr rfl fun B hb => ?_
  by_cases h : stains j ⊆ B
  · rw [mask,stains_cut h]
    split <;> simp
  obtain ⟨e,he,hh⟩ := not_subset.mp h
  have hv : ∏ e ∈ A \ B, pairBase a (j e) = 0 :=
    prod_eq_zero (mem_sdiff.mpr ⟨stain_sub hj he,hh⟩) (by simp [pairBase,stain_iff.mp he])
  simp [hv]

theorem Costed.masked (h : Costed a F) : Costed a (mask F) := by
  refine ⟨mask_input h.1,?_,fun A j => ?_⟩
  · intro A N
    refine le_trans (sum_le_sum fun j hj => ?_) (h.2.1 A N)
    rw [coat_mask _ _ _ _ (mem_box.mp hj).1]
    apply mul_le_mul_of_nonneg_right _ (bill_pos ..).le
    rw [mask]
    split <;> simp
  have he : stains (-j) = stains j := by ext e; simp
  rw [mask,he,h.2.2,mask]

end Arbor
end Plaquette
