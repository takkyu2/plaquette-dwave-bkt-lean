module

public import Plaquette.SlotPress
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The scalar and transported terms can be chosen separately for each source label. The leftover is determined by exact subtraction. -/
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


structure Plan (n : ℕ) where
  source : Batch n
  scalar : Label n → ℂ
  give : Offer n

def roll (j k : ℕ) (P : Packet n) := evolve (part n j k) P

namespace Plan

variable (d : Plan n)
def cash (j : ℕ) (X : Label n) := if tiles j X ≤ 1 then d.scalar X else 0

def left (j k : ℕ) (X : Label n) :=
  roll j k (d.source X) - d.cash j X • (1:Packet n) - ∑ o, funded j d.give X o

def output (j k : ℕ) := retain (d.left j k) (funded j d.give)

def tail (j k : ℕ) :=
  errorGas j k (slots n j) home (place j) (basal d.source) (d.output j k) (basal (d.cash j))

def direction (j : ℕ) := atSite j d.give

def next (j k : ℕ) : Batch n :=
  (restrictTo j (d.left j k) + singleSite (d.direction j)) + d.tail j k

def amount (j k : ℕ) := gas (band n (apart k)) (d.cash j) (labels n j)

theorem single_input (j k : ℕ) (x : Slot n) :
    input j k home (basal d.source) {x} = roll j k (basal d.source x) := by
  have hh : Fits (graph (reach j) home) {x} := by simp [Fits]
  rw [input,heatSet,term,ite_eq_left hh,prod_singleton,roll]

theorem split (j k : ℕ) :
    press home (fun x => input j k home (basal d.source) {x}) (slots n j) =
    press home (d.output j k + fun x =>
      algebraMap ℂ (Packet n) (basal (d.cash j) x)) (slots n j) := by
  funext X
  simp only [press_home,d.single_input]
  simp only [output,Pi.add_apply,basal,retain,roll,map_zero,
    add_zero,sum_const_zero]
  split
  · rw [left,Algebra.algebraMap_eq_smul_one,roll]
    abel
  rfl
end Plan

end Coarse
end Plaquette
