module

public import Plaquette.GrantStage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The norm of a complete family is witnessed by a local majorant, with no choice of maximizing test required. -/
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


variable {F H₀ : Batch n} {r : ℝ} {q v₀ : Label n → ℝ}

structure Rates (s h : ℝ) (j : ℕ) (r : ℝ) (F : Batch n) (q : Label n → ℝ) (M : ℝ) : Prop where
  good : ∀ X ∈ labels n j, Good s h j X (F X) (q X)
  pay : LocalSum j (labels n j) id (paidRate j r id q) M

def Sized (s h : ℝ) (j : ℕ) (r : ℝ) (F : Batch n) (M : ℝ) :=
  ∃ q, Rates s h j r F q M

theorem Rates.add (g : Rates s h j r F q M) (g' : Rates s h j r H₀ v₀ N) :
    Rates s h j r (F+H₀) (q+v₀) (M+N) := by
  refine ⟨fun X hx => (g.good X hx).add (g'.good X hx),?_⟩
  unfold paidRate
  simpa only [paidRate,Pi.add_def,mul_add] using g.pay.add g'.pay

theorem Rates.sized (g : Rates s h j r F q M) : Sized s h j r F M := ⟨_,g⟩
theorem Sized.base (g : Sized s h j r F M) : 0 ≤ M := by
  obtain ⟨_,g⟩ := g; exact g.pay.base

theorem Sized.mono (g : Sized s h j r F M) (he : M ≤ N) : Sized s h j r F N := by
  obtain ⟨_,g⟩ := g; exact ⟨_,g.good,g.pay.mono he⟩

theorem Sized.add (g : Sized s h j r F M) (g' : Sized s h j r H₀ N) :
    Sized s h j r (F+H₀) (M+N) := by
  obtain ⟨_,g⟩ := g; obtain ⟨_,g'⟩ := g'
  exact (g.add g').sized

variable {d : Plan n} {f : Label n → Site n → ℝ}
    (g : Grant s h j k d q f) (z : Wide n j k b) (hr : 9 ≤ r)
    (l : LocalSum j (labels n j) id (paidRate j r id (disburse q (funded j f))) M)
    (he : enough b r 1 M)

include g z hr l

include he

theorem Grant.tail : Sized s h k r (d.tail j k) (quadRate r b*M^2) := by
  have a := g.stage z.toZoom
  exact ⟨_,fun X _ => a.high X,(g.room z hr l).quadratic a.move a.allowed he⟩

end Coarse
end Plaquette
