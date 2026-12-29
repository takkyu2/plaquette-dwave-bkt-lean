module

public import Plaquette.IncidenceSpan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Scalars occur only at small labels. Drop contacts involving an inactive scalar without changing the forbidden set. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test
open Height hiding flat

variable {n j k d a : ℕ} {X Y Z₀ : Label n} {s h M N W b : ℝ}
    {P Q : Packet n} {o : Site n}
variable {α : Type} {G H J : Contact α} {A B C D E U V : Finset α} {x y : α}
    {X₀ Y₀ : α → Label n} {p u : α → Packet n} {w : α → ℂ} {m v : α → ℝ}


def thin (G : Contact α) (P : α → Prop) : Contact α where
  hit x y := x=y ∨ P x ∧ P y ∧ G.hit x y
  self _ := Or.inl rfl
  symm h := h.elim (fun e => Or.inl e.symm) fun h =>
    Or.inr ⟨h.2.1,h.1,G.symm h.2.2⟩

variable {pred : α → Prop}

theorem thin_edge (h : (thin G pred).hit x y) : G.hit x y :=
  h.elim (fun e => e ▸ G.self x) fun h => h.2.2

theorem thin_gas (h : ∀ x ∈ D, ¬pred x → w x = 0) (ha : A ⊆ D) (G : Contact α) :
    gas G w A = gas (thin G pred) w A := by
  refine sum_congr rfl fun U hu => ?_
  by_cases he : ∀ x ∈ U, pred x
  · have hh : Fits G U ↔ Fits (thin G pred) U :=
      ⟨fun hg x hx y hy e => hg x hx y hy (thin_edge e),
       fun ht x hx y hy e => ht x hx y hy (Or.inr ⟨he x hx,he y hy,e⟩)⟩
    simp only [term,hh]
  push Not at he
  obtain ⟨x,hx,hn⟩ := he
  have hz : ∏ y ∈ U, w y = 0 := prod_eq_zero hx (h x (ha (mem_powerset.mp hu hx)) hn)
  simp [term,hz]

variable [DecidableEq α]

theorem thin_piece (h : ∀ x ∈ D, ¬pred x → w x = 0) (ha : A ⊆ D)
    (G : Contact α) (B : Finset α) :
    piece G w B A = piece (thin G pred) w B A := by
  refine mob_congr fun U hu => ?_
  have hs := hu.trans ha
  rw [quotGas,thin_gas h (sdiff_subset.trans hs),thin_gas h hs,quotGas]

theorem thin_budget (h : ∀ x ∈ D, ¬pred x → w x = 0) (ha : A ⊆ D)
    (G : Contact α) (m : α → ℝ) :
    budget G D w m A = fuse (many (thin G pred) m w (fringe G D)) A := by
  unfold budget fuse
  refine sum_congr rfl fun U _ => sum_congr rfl fun V hv => ?_
  simp only [many,thin_piece h ((mem_powerset.mp hv).trans ha) G]

end Coarse
end Plaquette
