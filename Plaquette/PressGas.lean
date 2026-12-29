module

public import Plaquette.Islands
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Merge all choices with the same output label. No surjectivity of the labeling is required. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Polymer
open scoped Classical

variable {α : Type} {G : Contact α} {A B D E U V : Finset α} {x y : α}
variable [DecidableEq α] {R : Type} [CommSemiring R] {f g : Finset α → R} {u v : α → R}

variable {β : Type} [DecidableEq β] {H : Contact β} {p : α → β} {S T : Finset β}

def press (p : α → β) (u : α → R) (D : Finset α) (i : β) :=
  ∑ x ∈ D with p x = i, u x

def below (p : α → β) (D : Finset α) (S : Finset β) :=
  D.filter fun x => p x ∈ S

omit [DecidableEq α] in
@[simp] theorem mem_below : x ∈ below p D S ↔ x ∈ D ∧ p x ∈ S := mem_filter

theorem below_gas (he : ∀ x ∈ D, ∀ y ∈ D, G.hit x y ↔ H.hit (p x) (p y))
    (u : α → R) (S : Finset β) :
    gas G u (below p D S) = gas H (press p u D) S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|⟨i,hi⟩
    · have hv : below p D ∅ = ∅ := by ext x; simp
      rw [h,hv,gas_empty,gas_empty]
    let A := D.filter fun x => p x = i
    have ha : A ⊆ below p D S := by
      intro x hx
      obtain ⟨hx,hy⟩ := mem_filter.mp hx
      exact mem_below.mpr ⟨hx,by rw [hy]; exact hi⟩
    have hc : Clique G A := by
      intro x hx y hy
      obtain ⟨hx,hi⟩ := mem_filter.mp hx
      obtain ⟨hy,hj⟩ := mem_filter.mp hy
      exact (he _ hx _ hy).mpr (by rw [hi,hj]; exact H.self _)
    have ht : below p D S \ A = below p D (S.erase i) := by
      ext x; by_cases hx : x ∈ D <;> simp [A,hx,and_comm]
    have hv : S \ hood H S i ⊂ S :=
      ⟨sdiff_subset,fun h => (mem_sdiff.mp (h hi)).2 (mem_hood.mpr ⟨hi,H.self i⟩)⟩
    rw [gas_clique ha hc,ht,ih _ (erase_ssubset hi),gas_erase hi H,add_comm (gas H (press p u D) (S.erase i)),
      press,sum_mul]
    refine congrArg (·+_) (sum_congr rfl fun x hx => ?_)
    obtain ⟨hs,hx⟩ := mem_filter.mp hx
    have hq : below p D S \ hood G (below p D S) x = below p D (S \ hood H S i) := by
      ext y
      by_cases hy : y ∈ D
      · simp only [mem_sdiff,mem_hood,mem_below,he _ hs _ hy,hx]; tauto
      simp [hy]
    rw [hq,ih _ hv]

theorem gas_press (he : ∀ x ∈ D, ∀ y ∈ D, G.hit x y ↔ H.hit (p x) (p y))
    (hs : ∀ x ∈ D, p x ∈ S) (u : α → R) :
    gas G u D = gas H (press p u D) S := by
  have ha : below p D S = D := by ext x; exact mem_below.trans (and_iff_left_of_imp (hs x))
  rw [← below_gas he,ha]

end Polymer
end Plaquette
