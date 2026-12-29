module

public import Plaquette.PermuteGas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Restricted covariance of the residual term, higher part, and regrouped gas. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Polymer
open scoped Classical

variable {α : Type} {σ : Equiv.Perm α} {G H : Contact α} {A B D E : Finset α} {x y : α}
    {R : Type} [CommRing R] {τ : R →+* R} {u : α → R}
    {ε : ℂ →+* ℂ} {w : α → ℂ}


variable [DecidableEq α] [Algebra ℂ R] {f : Finset α → R}

omit [Algebra ℂ R] in
theorem Preserves.renew (g : Preserves σ G) (hu : ∀ x ∈ D, u (σ x) = τ (u x))
    (hf : ∀ A ⊆ D, f (σ.finsetCongr A) = τ (f A)) (ha : A ⊆ D) :
    Polymer.renew G f u (σ.finsetCongr A) = τ (Polymer.renew G f u A) := by
  rw [Polymer.renew,Polymer.renew,g.solo,g.rest,hf _ ((rest_sub G A).trans ha),
    map_mul,map_prod,pass_prod]
  exact congrArg (· * _) (prod_congr rfl fun _ hx => hu _ (ha (solo_sub G A hx)))

theorem Preserves.higher (g : Preserves σ G) (hs : ∀ c v, τ (c • v) = ε c • τ v)
    (hu : ∀ x ∈ D, w (σ x) = ε (w x)) (hf : ∀ A ⊆ D, f (σ.finsetCongr A) = τ (f A))
    (ha : A ⊆ D) :
    Polymer.higher G (σ.finsetCongr D) w f (σ.finsetCongr A) =
      τ (Polymer.higher G D w f A) := by
  rw [Polymer.higher,Polymer.higher,fuse,fuse,pass_set,pass_sum,map_sum]
  refine sum_congr rfl fun U hU => ?_
  rw [pass_sum,map_sum]
  refine sum_congr rfl fun V hV => ?_
  have hw : ∀ x ∈ V, w (σ x) = ε (w x) := fun _ hx => hu _ (ha (mem_powerset.mp hV hx))
  rw [← show σ.finsetCongr (U∪V) = σ.finsetCongr U ∪ σ.finsetCongr V from map_union ..,
    g.fringe,g.piece hw,hf U ((mem_powerset.mp hU).trans ha)]
  simp only [σ.finsetCongr.injective.eq_iff,apply_ite τ,hs,map_zero,
    show (σ.finsetCongr U).card=U.card from card_map _,show (σ.finsetCongr V).card=V.card from card_map _]

end Polymer
end Plaquette
