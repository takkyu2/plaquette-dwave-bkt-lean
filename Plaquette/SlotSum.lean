module

public import Plaquette.PlanOnce
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The local norm counts the sum of allocation costs at a given old label. Dummy choices have no volume cost. -/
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


def disburse (m : Label n → ℝ) (p : Label n → Site n → ℝ) (X : Label n) :=
  m X + ∑ o, p X o

theorem slot_sum (j : ℕ) (r : ℝ) (m : Label n → ℝ) (p : Label n → Site n → ℝ) (o : Site n) :
    ∑ x ∈ around (slots n j) home (spanR j) o, paidRate j r home (retain m p) x =
    ∑ X ∈ around (labels n j) id (spanR j) o, paidRate j r id (disburse m p) X := by
  unfold around
  rw [sum_filter,slots_sum,sum_filter]
  refine sum_congr rfl fun X _ => ?_
  simp only [home,retain,paidRate,id_eq,disburse]
  by_cases h : Near X (spanR j) o <;> simp [h,mul_add,mul_sum]

def sumSlot (j : ℕ) (m : Label n → ℝ) (p : Label n → Site n → ℝ) :=
  retain m (funded j p)

structure Grant (s h : ℝ) (j k : ℕ) (d : Plan n)
    (m : Label n → ℝ) (v : Label n → Site n → ℝ) : Prop where
  source : ∀ X ∈ labels n j, Good s h j X (d.source X) (m X)
  stay : ∀ X ∈ labels n j, Good s h k X (d.left j k X) (m X)
  scalar : ∀ X ∈ labels n j, ‖d.cash j X‖ ≤ m X
  root : ∀ X ∈ labels n j, ∀ o, valid j X o → Good s h k {o} (d.give X o) (v X o)

variable {d : Plan n} {q : Label n → ℝ} {r : ℝ} {f : Label n → Site n → ℝ}

theorem Grant.old (g : Grant s h j k d q f) :
    ∀ x ∈ slots n j, Good s h j (place j x) (basal d.source x) (sumSlot j q f x) := by
  rintro ⟨X,a⟩ hx
  cases a
  · exact g.source X (mem_slots.mp hx)
  rename_i o
  change Good s h j _ 0 (funded j f X o)
  refine (Good.zero ..).mono ?_
  rw [funded]
  split
  · exact (g.root X (mem_slots.mp hx) _ (by assumption)).cost.nonneg
  exact le_rfl

theorem Grant.new (g : Grant s h j k d q f) :
    ∀ x ∈ slots n j, Good s h k (place j x) (d.output j k x) (sumSlot j q f x) := by
  rintro ⟨X,a⟩ hx
  cases a
  · exact g.stay X (mem_slots.mp hx)
  rename_i o
  simp only [place,Plan.output,sumSlot,retain,funded]
  split
  · exact g.root _ (mem_slots.mp hx) o (by assumption)
  exact Good.zero ..

end Coarse
end Plaquette
