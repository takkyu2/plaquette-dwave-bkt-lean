module

public import Plaquette.HigherGas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! After regrouping, sum all the singleton residuals at the new labels, exactly once per input choice. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Polymer
open scoped Classical

variable {α : Type} {G : Contact α} {A B D E U V : Finset α} {x y : α}
variable [DecidableEq α] {R : Type} [CommRing R] [Algebra ℂ R]
    {f : Finset α → R} {u : α → R} {w : α → ℂ}


variable {β : Type} [DecidableEq β] {K : Contact α} {l : Finset α → β}

theorem pack_split (h : ∀ x ∈ D, gas G w {x} ≠ 0) (f : Finset α → R)
    (K : Contact α) (l : Finset α → β) (i : β) :
    packUp K D l (dressed G D w f) i =
      press (fun x => l {x}) (fun x => f {x}) D i + packUp K D l (higher G D w f) i := by
  let S := (zones K D).filter (fun A => l A = i)
  have hp (A : Finset α) (ha : A ∈ S) :
      dressed G D w f A = (if A.card = 1 then f A else 0) + higher G D w f A := by
    obtain ⟨ha,_⟩ := mem_filter.mp ha
    obtain ⟨hs,hk⟩ := mem_zones.mp ha
    by_cases he : A.card = 1
    · rw [ite_eq_left he]
      obtain ⟨x,rfl⟩ := card_eq_one.mp he
      exact dressed_split (h x (hs (mem_singleton_self x))) _ _
    rw [ite_eq_right he,zero_add]
    exact dressed_large _ _ _ _ (by have := card_pos.mpr hk.1; omega)
  unfold packUp press
  rw [sum_congr rfl hp,sum_add_distrib,← sum_filter]
  refine congrArg (·+_) (Eq.symm (sum_bij (fun x _ => ({x}:Finset α)) ?_ ?_ ?_ (fun _ _ => rfl)))

  · intro x hx
    obtain ⟨hs,he⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_zones.mpr
      ⟨singleton_subset_iff.mpr hs,Linked.single K x⟩,he⟩,card_singleton _⟩
  · intro x _ y _ he
    exact singleton_injective he
  intro A ha
  obtain ⟨ha,hc⟩ := mem_filter.mp ha
  obtain ⟨x,rfl⟩ := card_eq_one.mp hc
  obtain ⟨hz,hx⟩ := mem_filter.mp ha
  exact ⟨x,mem_filter.mpr ⟨singleton_subset_iff.mp (mem_zones.mp hz).1,hx⟩,rfl⟩

theorem pack_renew (h : ∀ x ∈ D, gas G w {x} ≠ 0) (he : f ∅ = 1)
    (K : Contact α) (l : Finset α → β) (u : α → R) :
    packUp K D l (dressed G D w (renew G f u)) =
      press (fun x => l {x}) u D + packUp K D l (higher G D w (renew G f u)) := by
  funext i
  rw [pack_split h,Pi.add_apply,show (fun x => renew G f u {x}) = u from funext (one_renew G he u)]

end Polymer
end Plaquette
