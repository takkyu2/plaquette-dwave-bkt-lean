module

public import Plaquette.GasLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Compare two scalar partition functions agreeing on every remote label. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test
open Height hiding flat

variable {n j k d : ℕ} {X Y : Label n} {o x y : Site n} {P Q : Packet n}
    {F : Batch n} {i l : Bool} {t : ℝ}

variable {s h b r M N : ℝ} {I : Flow n} {φ ψ : Face n} {U : Test.Z n}
    {T : Tagged n → ℂ}

variable {D : Background n} {G : Batch n} {v : State n} {Y₀ : Label n}

variable {q : Label n → ℝ} {a c : Plan n}

theorem difference_log (hr : LocalSum j (labels n j) id q M) (z : Zoom n j k b)
    (hh : crowd b*M ≤ 1/16) (hd : ∀ X ∈ labels n j, ‖a.cash j X‖ ≤ q X)
    (he : ∀ X ∈ labels n j, ‖c.cash j X‖ ≤ q X)
    (hf : ∀ X ∈ labels n j, D.remote j X → a.cash j X = c.cash j X) :
    ∃ l : ℂ, a.amount j k = Complex.exp l * c.amount j k ∧ ‖l‖ ≤ 8 * D.lossZone * M := by
  let A := labels n j
  let B := A.filter fun X => ¬ D.remote j X
  let H := edgeGas j k (id : Label n → Label n)
  have hs : Sparse H q A := hr.sparse z (fun _ h => (mem_labels.mp h).1) hh
  have hl : B ⊆ A := filter_subset ..
  obtain ⟨u,hu,h₁⟩ := hs.remove_log hd (Subset.refl _) hl
  obtain ⟨v,hv,h₂⟩ := hs.remove_log he (Subset.refl _) hl
  have hq : ∑ X ∈ B, q X ≤ D.lossZone*M := by
    have h₃ := Background.near_total hr D ((span_mono z.scale_lt.le).trans z.fits)
    simpa only [B,A,sum_filter,ite_not,Background.nearby] using h₃

  have eq (d : Plan n) : d.amount j k = gas H (d.cash j) A := by
    have hc : ∀ x ∈ A, ¬ small j id x → d.cash j x = 0 := by
      intro x _ hh
      exact ite_eq_right hh
    exact thin_gas hc (Subset.refl _) (mid k id)
  have same : gas H (a.cash j) (A\B) = gas H (c.cash j) (A\B) := by
    refine gas_congr (fun x hx => hf x (mem_sdiff.mp hx).1 ?_) H
    exact by_contra fun hn => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,hn⟩)
  refine ⟨u-v,?_,?_⟩
  · rw [eq,eq,hu,hv,same,Complex.exp_sub,← mul_assoc,div_mul_cancel₀ _ (Complex.exp_ne_zero _)]
  exact (norm_sub_le ..).trans (by linarith)

end Coarse
end Plaquette
