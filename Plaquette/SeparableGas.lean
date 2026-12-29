module

public import Plaquette.MultiMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Factors indexed by arbitrary subsets, multiplicative across a gap. No division or nonvanishing is required for the subset weights. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Polymer
open scoped Classical

variable {α : Type} {G : Contact α} {A B D E U V : Finset α} {x y : α}
variable [DecidableEq α] {R : Type} [CommSemiring R] {f g : Finset α → R} {u v : α → R}


def total (f : Finset α → R) (D : Finset α) := ∑ U ∈ D.powerset, f U

structure Factor (G : Contact α) (D : Finset α) (f : Finset α → R) : Prop where
  unit : f ∅ = 1
  split : ∀ A ⊆ D, ∀ B ⊆ D, Apart G A B → f (A∪B) = f A * f B

theorem Factor.restrict (h : Factor G D f) (ha : A ⊆ D) : Factor G A f :=
  ⟨h.unit,fun _ hu _ hv => h.split _ (hu.trans ha) _ (hv.trans ha)⟩

theorem Factor.coarsen {H : Contact α} (h : Factor G D f)
    (he : ∀ x ∈ D, ∀ y ∈ D, G.hit x y → H.hit x y) : Factor H D f :=
  ⟨h.unit,fun _ ha _ hb hab => h.split _ ha _ hb fun x hx y hy e =>
    hab x hx y hy (he x (ha hx) y (hb hy) e)⟩

theorem term_factor (G : Contact α) (D : Finset α) (u : α → R) :
    Factor G D (term G u) := ⟨term_empty ..,fun _ _ _ _ h => h.term u⟩

omit [DecidableEq α] in
@[simp] theorem total_empty (f : Finset α → R) : total f ∅ = f ∅ := by simp [total]

theorem Factor.pin (h : Factor G D f) (x : α) :
    total f D = (∑ A ∈ pinned G D x, f A * total f (exterior G D A)) + total f (D.erase x) := by
  unfold total
  rw [sum_all_pin G D x f]
  refine congrArg (·+_) (sum_congr rfl fun A ha => ?_)
  rw [mul_sum]
  exact sum_congr rfl fun V hv => h.split A (mem_pinned.mp ha).1 V
    ((mem_powerset.mp hv).trans (filter_subset ..))
    ((apart_exterior G D A).sub (Subset.refl _) (mem_powerset.mp hv))

omit [DecidableEq α] in
theorem exterior_lt (h : A ⊆ D) (ha : A.Nonempty) :
    exterior G D A ⊂ D := by
  refine ⟨filter_subset ..,fun hk => ?_⟩
  obtain ⟨x,hx⟩ := ha
  exact (mem_exterior.mp (hk (h hx))).2 x hx (G.self x)

theorem Factor.unique (h : Factor G D f) (k : Factor G D g)
    (hc : ∀ A ⊆ D, Linked G A → f A = g A) (ha : A ⊆ D) :
    f A = g A := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with he|⟨x,hx⟩
    · rw [he,h.unit,k.unit]
    have hU := clump_sub G A x
    have hv := hU.trans ha
    have hw : A \ clump G A x ⊆ D := sdiff_subset.trans ha
    have he := split_clump G A x
    have hi := h.split _ hv _ hw he
    have hh := k.split _ hv _ hw he
    rw [union_sdiff_of_subset hU] at hi hh
    rw [hi,hh,hc _ hv (linked_clump G hx),ih _ (by
      exact ⟨sdiff_subset,fun e => (mem_sdiff.mp (e hx)).2 (mem_self G hx)⟩) hw]

end Polymer
end Plaquette
