module

public import Plaquette.PermuteHigh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Permuting all arguments of the final grouping including the label of the output. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Polymer
open scoped Classical

variable {α : Type} {σ : Equiv.Perm α} {G H : Contact α} {A B D E : Finset α} {x y : α}
    {R : Type} [CommRing R] {τ : R →+* R} {u : α → R}
    {ε : ℂ →+* ℂ} {w : α → ℂ}


variable {β : Type} [DecidableEq β] {ℓ : Equiv.Perm β} {L : Finset α → β} {f : Finset α → R}

theorem Preserves.pack (g : Preserves σ G)
    (hf : ∀ A ⊆ D, f (σ.finsetCongr A) = τ (f A))
    (hL : ∀ A ⊆ D, L (σ.finsetCongr A) = ℓ (L A)) (Y : β) :
    packUp G (σ.finsetCongr D) L f (ℓ Y) = τ (packUp G D L f Y) := by
  rw [packUp,packUp,press,press,sum_filter,sum_filter,g.zones,pass_sum,map_sum]
  refine sum_congr rfl fun A ha => ?_
  have h := (mem_zones.mp ha).1
  simp only [hL _ h,ℓ.injective.eq_iff,hf _ h,apply_ite τ,map_zero]

end Polymer
end Plaquette
