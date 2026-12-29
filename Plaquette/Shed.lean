module

public import Plaquette.SoloFuse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Redistribution among identical labels. Scalar choices can then be extracted with their exact exclusion region. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Polymer
open scoped Classical

variable {α : Type} {G : Contact α} {A B D E U V : Finset α} {x y : α}
variable [DecidableEq α] {R : Type} [CommSemiring R] {f g : Finset α → R} {u v : α → R}

variable {β : Type} [DecidableEq β] {H : Contact β} {p : α → β} {S T : Finset β}

omit [DecidableEq α] in
theorem press_exterior (he : ∀ x ∈ D, ∀ y ∈ D, G.hit x y ↔ H.hit (p x) (p y))
    (ha : A ⊆ D) (u : α → R) (i : β) :
    press p u (exterior G D A) i =
      if ∀ x ∈ A, ¬H.hit (p x) i then press p u D i else 0 := by
  have hc (y : α) (hy : y ∈ D) (hp : p y = i) :
      (∀ x ∈ A, ¬G.hit x y) ↔ ∀ x ∈ A, ¬H.hit (p x) i :=
    forall_congr' fun _ => forall_congr' fun hx => by rw [he _ (ha hx) _ hy,hp]
  split
  · rename_i hv
    unfold press
    congr 1
    ext y
    rw [mem_filter,mem_filter,mem_exterior]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(hc _ h.1 h.2).mpr hv⟩,h.2⟩⟩
  rename_i hv
  exact sum_eq_zero fun y hy => by
    obtain ⟨hs,hp⟩ := mem_filter.mp hy
    obtain ⟨hy,hh⟩ := mem_exterior.mp hs
    exact False.elim (hv ((hc _ hy hp).mp hh))

theorem redistribution (he : ∀ x ∈ D, ∀ y ∈ D, G.hit x y ↔ H.hit (p x) (p y))
    (hp : press p u D = press p v D) (f : Finset α → R) :
    total (renew G f u) D = total (renew G f v) D := by
  have ht (w : α → R) : total (renew G f w) D =
      ∑ A ∈ D.powerset, gas G w (exterior G D A) * renew G f 0 A := by
    simpa only [zero_add] using renew_total G D f 0 w
  rw [ht,ht]
  refine sum_congr rfl fun A ha => ?_
  have hs : exterior G D A ⊆ D := filter_subset ..
  have he' := fun x hx y hy => he x (hs hx) y (hs hy)
  have hu (x : α) (hx : x ∈ exterior G D A) : p x ∈ D.image p :=
    mem_image_of_mem _ (hs hx)
  rw [gas_press he' hu u,gas_press he' hu v]
  refine congrArg (· * _) (gas_congr (fun i _ => ?_) _)
  rw [press_exterior he (mem_powerset.mp ha),press_exterior he (mem_powerset.mp ha),hp]

theorem Factor.extract (h : Factor G D f)
    (he : ∀ x ∈ D, ∀ y ∈ D, G.hit x y ↔ H.hit (p x) (p y))
    (hp : press p (fun x => f {x}) D = press p (u+v) D) :
    total f D = ∑ A ∈ D.powerset, gas G v (exterior G D A) * Polymer.renew G f u A := by
  have hv : total f D = total (Polymer.renew G f (fun x => f {x})) D :=
    sum_congr rfl fun _ ha => h.change (mem_powerset.mp ha)
  rw [hv,redistribution he hp,renew_total]

end Polymer
end Plaquette
