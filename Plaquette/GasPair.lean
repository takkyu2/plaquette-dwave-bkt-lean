module

public import Plaquette.CostPiece
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! An exact partition ratio factors across independent components, even for a common excluded set. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Polymer
open scoped Classical

variable {α : Type} {G : Contact α} {A B D E U V : Finset α} {x y : α}

variable [DecidableEq α] {w : α → ℂ}

theorem subset_join {R : Type} [AddCommMonoid R] (h : Disjoint A B)
    (F : Finset α → R) :
    ∑ U ∈ (A∪B).powerset, F U =
      ∑ V ∈ A.powerset, ∑ W ∈ B.powerset, F (V∪W) := by
  induction A using Finset.induction_on generalizing F with
  | empty => simp
  | @insert x A hx ih =>
    obtain ⟨hy,hd⟩ := disjoint_insert_left.mp h
    rw [insert_union,sum_powerset_insert (by simp [hx,hy]),sum_powerset_insert hx,ih hd,ih hd]
    simp only [insert_union]

theorem Apart.gas {R : Type} [CommSemiring R] (h : Apart G A B) (w : α → R) :
    Polymer.gas G w (A∪B) = Polymer.gas G w A * Polymer.gas G w B := by
  rw [Polymer.gas,subset_join h.disjoint,Polymer.gas,Polymer.gas,sum_mul]
  refine sum_congr rfl fun V hv => ?_
  rw [mul_sum]
  exact sum_congr rfl fun W hw => (h.sub (mem_powerset.mp hv) (mem_powerset.mp hw)).term w

theorem Apart.ratio (h : Apart G A B) (w : α → ℂ) (U : Finset α) :
    quotGas G w U (A∪B) = quotGas G w U A * quotGas G w U B := by
  unfold quotGas
  rw [union_sdiff_distrib,h.gas,(h.sub sdiff_subset sdiff_subset).gas,mul_div_mul_comm]

theorem split_mob {f : Finset α → ℂ} (hd : Disjoint A B)
    (h : ∀ U ⊆ A, ∀ V ⊆ B, f (U∪V) = f U * f V) :
    mob f (A∪B) = mob f A * mob f B := by
  rw [mob,subset_join hd,mob,mob,sum_mul]
  refine sum_congr rfl fun U hu => ?_
  rw [mul_sum]
  refine sum_congr rfl fun V hv => ?_
  have ha := mem_powerset.mp hu
  have hb := mem_powerset.mp hv
  rw [h U ha V hb,card_union_of_disjoint hd,card_union_of_disjoint (hd.mono ha hb),
      show A.card + B.card - (U.card + V.card) = (A.card-U.card)+(B.card-V.card) by
        have := card_le_card ha; have := card_le_card hb; omega,pow_add]
  ring

theorem Apart.piece (h : Apart G A B) (w : α → ℂ) (U : Finset α) :
    Polymer.piece G w U (A∪B) = Polymer.piece G w U A * Polymer.piece G w U B :=
  split_mob h.disjoint fun _ ha _ hb => (h.sub ha hb).ratio w U

theorem piece_congr (h : ∀ x ∈ A, x ∈ B ↔ x ∈ D) (G : Contact α) (w : α → ℂ) :
    piece G w B A = piece G w D A := by
  refine mob_congr fun S hs => ?_
  have he : S \ B = S \ D := by
    ext x
    by_cases hx : x ∈ S
    · simp [hx,h x (hs hx)]
    simp [hx]
  rw [quotGas,quotGas,he]

end Polymer
end Plaquette
