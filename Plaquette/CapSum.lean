module

public import Plaquette.FringePrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Root a connected contribution at any input from a prescribed set. Arbitrary conditions on the output are allowed. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Polymer
open scoped Classical

variable {α : Type} {G : Contact α} {A B D E U V : Finset α} {x y : α}

variable [DecidableEq α] {d r : α → ℝ} {f g : Finset α → ℝ}
    {S : Finset (Finset α)} {W : Finset α}

theorem Law.nearby (h : Law G D f d) (hd : ∀ x ∈ D, 0 ≤ d x)
    (hr : ∀ x ∈ D, 4*∑ y ∈ hood G D x, d y ≤ r x)
    (hw : W ⊆ D) (hc : ∀ A ∈ S, A ⊆ D ∧ Linked G A ∧ ∃ x ∈ W, x ∈ A) :
    ∑ A ∈ S, f A / (∏ y ∈ A, Real.exp (r y)) ≤ 2*∑ x ∈ W, d x := by
  refine le_trans (b:=∑ x ∈ W, ∑ A ∈ pinned G D x, f A / (∏ y ∈ A, Real.exp (r y))) ?_ ?_
  · refine cover_sum (fun x _ A ha => div_nonneg (h.nonneg _ (mem_pinned.mp ha).1)
      (prod_nonneg fun _ _ => (Real.exp_pos _).le)) ?_
    intro A ha
    obtain ⟨hs,he,x,hx,hu⟩ := hc A ha
    exact ⟨x,hx,mem_pinned.mpr ⟨hs,hu,he⟩⟩
  rw [mul_sum]
  exact sum_le_sum fun _ hx => h.paid hd hr (hw hx)

theorem Law.region (h : Law G D f d) (hd : ∀ x ∈ D, 0 ≤ d x)
    (hr : ∀ x ∈ D, 4*∑ y ∈ hood G D x, d y ≤ r x)
    (hw : W ⊆ D) (hc : ∀ A ∈ S, A ⊆ D ∧ Linked G A ∧ ∃ x ∈ W, x ∈ A)
    {t : ℝ} (he : ∀ A ∈ S, t * g A * (∏ y ∈ A, Real.exp (r y)) ≤ f A) :
    t * ∑ A ∈ S, g A ≤ 2*∑ x ∈ W, d x := by
  rw [mul_sum]
  refine le_trans ?_ (h.nearby hd hr hw hc)
  exact sum_le_sum fun A ha => (le_div_iff₀ (prod_pos fun _ _ => Real.exp_pos _)).mpr (he A ha)

theorem Law.pair_region (h : Law G D f d) (hd : ∀ x ∈ D, 0 ≤ d x)
    (hr : ∀ x ∈ D, 8*∑ y ∈ hood G D x, d y ≤ r x)
    {H : Contact α} (hh : Sparse H d D) (hg : ∀ x ∈ D, ∀ y ∈ D, H.hit x y → G.hit x y)
    (hw : W ⊆ D) (hc : ∀ A ∈ S, A ⊆ D ∧ Linked G A ∧ ∃ x ∈ W, x ∈ A)
    {t : ℝ} (he : ∀ A ∈ S, t * g A * (∏ y ∈ A, Real.exp (r y)) ≤ Polymer.both f (heap H d) A) :
    t * ∑ A ∈ S, g A ≤ 4*∑ x ∈ W, d x := by
  have hn : ∀ x ∈ D, 0 ≤ (d+d) x := fun _ hx => add_nonneg (hd _ hx) (hd _ hx)
  have hq : ∀ x ∈ D, 4*∑ y ∈ hood G D x, (d+d) y ≤ r x := by
    intro x hx
    simp only [Pi.add_apply,sum_add_distrib]
    linarith only [hr x hx]
  refine ((h.both (hh.law hg)).region hn hq hw hc he).trans_eq ?_
  simp only [Pi.add_apply,sum_add_distrib]
  ring

end Polymer
end Plaquette
