module

public import Plaquette.SkyTilt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Removal of all scalar labels controls both the value and its reciprocal. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Coarse.Sky
open scoped Classical
open Polymer Test
open Height hiding flat

variable {n j k d m : ℕ} {X Y : Label n} {o x y : Site n}
    {P Q : Packet n} {F G : Batch n} {i l : Bool} {t u : ℝ}
    {a s h b r M N ρ E R T U V : ℝ} {z : ℂ} {v : State n} {D₀ : Background n}

variable {S W : Set ℂ} {P₀ Q₀ : ℂ → Packet n} {c : ℂ → ℂ}
    {p : ℂ → Batch n} {f₀ : ℂ → ℂ}

variable {η : ℝ} {w : ℂ → Batch n}

theorem local_sum_bound {q : Label n → ℝ} (h : LocalSum j (labels n j) id q M)
    (hj : spanR j ≤ side n) : ∑ X ∈ labels n j, q X ≤ (side n:ℝ)^2*M := by
  refine le_trans ?_ (h.total hj (fun _ hx => (mem_labels.mp hx).1))
  have he : 1 ≤ lengthR j := by unfold lengthR spanR;push_cast;exact one_le_pow₀ (by norm_num)
  exact le_mul_of_one_le_left (sum_nonneg fun _ hx => h.nonneg _ hx) (one_le_pow₀ he)

theorem size_log {q : Label n → ℝ} {p : Plan n}
    (hr : LocalSum j (labels n j) id q M) (hc : Zoom n j k b)
    (hh : crowd b*M ≤ 1/16) (hd : ∀ X ∈ labels n j, ‖p.cash j X‖ ≤ q X) :
    ∃ l : ℂ, p.amount j k = Complex.exp l ∧ ‖l‖ ≤ 4*((side n:ℝ)^2*M) := by
  let H := edgeGas j k (id : Label n → Label n)
  have hs : Sparse H q (labels n j) := hr.sparse hc (fun _ h => (mem_labels.mp h).1) hh
  obtain ⟨u,hu,h₁⟩ := hs.remove_log hd (Subset.refl _) (Subset.refl _)
  rw [Finset.sdiff_self,gas_empty,mul_one] at hu
  have ht : ∀ x ∈ labels n j, ¬ small j id x → p.cash j x = 0 := fun _ _ hh => ite_eq_right hh
  exact ⟨u,(thin_gas ht (Subset.refl _) (mid k id)).trans hu,h₁.trans
    (mul_le_mul_of_nonneg_left
      (local_sum_bound hr ((span_mono hc.scale_lt.le).trans hc.fits)) (by norm_num))⟩

variable (c₀ : Setup n s h j k b r ρ) (g : Valid s h j r M v)
    (hs : enough b r 1 (capacity M v.t))

include c₀ g hs

theorem Valid.size :
    ∃ l : ℂ, v.takeOut j k = Complex.exp l ∧ ‖l‖ ≤ 4*((side n:ℝ)^2*globalFee M v.t) := by
  obtain ⟨q,hq⟩ := g.good
  have hu := c₀.reference_fee hq g.ready
  have hl := hu.reduce c₀.one
  have hm : crowd b * globalFee M v.t ≤ 1/16 := by
    apply le_trans _ hs
    apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (crowd_one c₀.wide.pos.le))
    rw [capacity,Complex.norm_real,Real.norm_eq_abs,← globalFee]
    rw [← mul_assoc]
    exact le_mul_of_one_le_left hl.base (by linarith [c₀.one])
  apply size_log (p:=basic j k v.F v.t) hl c₀.wide.toZoom hm
  intro X hx
  have ht := (hu.good X hx).heat c₀.wide.scale_lt.le
  rw [Plan.cash]
  split
  · exact ht.cost.fixed_value c₀.pos.le
  rw [norm_zero];exact ht.cost.nonneg


end Coarse.Sky
end Plaquette
