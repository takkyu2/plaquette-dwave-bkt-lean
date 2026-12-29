module

public import Plaquette.Quadrate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Assign a separate choice to each possible destination of a moved term. A single additional choice keeps the original support. -/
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


abbrev Slot (n : ℕ) := Label n × Option (Site n)
abbrev Batch (n : ℕ) := Label n → Packet n
abbrev Offer (n : ℕ) := Label n → Site n → Packet n

def slots (n j : ℕ) := labels n j ×ˢ (univ : Finset (Option (Site n)))

def home (z : Slot n) : Label n := z.1

def valid (j : ℕ) (X : Label n) (o : Site n) := tiles j X ≤ 1 ∧ o ∈ X

def place (j : ℕ) (z : Slot n) : Label n :=
  match z.2 with
  | none => z.1
  | some o => if valid j z.1 o then {o} else z.1

def retain {R : Type} (u : Label n → R) (v : Label n → Site n → R) (z : Slot n) :=
  match z.2 with
  | none => u z.1
  | some o => v z.1 o

def basal {R : Type} [Zero R] (u : Label n → R) := retain u (fun _ _ => 0)

def funded {R : Type} [Zero R] (j : ℕ) (u : Label n → Site n → R) (X : Label n) (o : Site n) :=
  if valid j X o then u X o else 0

@[simp] theorem mem_slots {z : Slot n} : z ∈ slots n j ↔ z.1 ∈ labels n j := by
  simp [slots]

theorem place_move (z : Slot n) (hz : z ∈ slots n j) :
    Move j (home z) (place j z) := by
  have hh := (mem_labels.mp (mem_slots.mp hz)).1
  obtain ⟨X,t⟩ := z
  cases t
  · exact Move.self _ hh
  rename_i o
  simp only [place,home]
  split
  · rename_i hv; exact Move.root (small_of_tiles hv.1 hv.2)
  exact Move.self _ hh

theorem place_in (hj : j ≤ k) (z : Slot n) (hz : z ∈ slots n j) :
    place j z ∈ labels n k := by
  have hh := mem_labels.mpr (link_mono (mem_labels.mp (mem_slots.mp hz)) (reach_le hj))
  obtain ⟨X,t⟩ := z
  cases t
  · exact hh
  rename_i o
  simp only [place]
  split
  · exact one_label _ _
  exact hh

theorem slots_sum {R : Type} [AddCommMonoid R] (j : ℕ) (f : Slot n → R) :
    ∑ z ∈ slots n j, f z =
    ∑ X ∈ labels n j, (f (X,none) + ∑ o, f (X,some o)) := by
  rw [slots,sum_product]
  exact sum_congr rfl fun X _ => Fintype.sum_option _

end Coarse
end Plaquette
