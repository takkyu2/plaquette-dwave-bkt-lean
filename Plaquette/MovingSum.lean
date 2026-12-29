module

public import Plaquette.Moving
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Closure of the moving sums under products, summation, and extraction. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test
open Height hiding flat

variable {n j k d : ℕ} {X Y : Label n} {o x y : Site n} {P Q : Packet n}
    {F : Batch n} {i l : Bool} {t : ℝ}

variable {S T : Set ℝ} {P₀ Q₀ : ℝ → Packet n} {c : ℝ → ℂ}
    {p : ℝ → Batch n} {r : ℝ → ℝ}


namespace Moves
variable {α : Type} {A : Finset α} {u : ℝ → α → Packet n}

theorem sum (h : ∀ i ∈ A, Moves S (fun x => u x i)) :
    Moves S (fun x => ∑ i ∈ A, u x i) := by
  induction A using Finset.induction_on with
  | empty => simpa using Moves.constant (n:=n) S 0
  | @insert i A hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem prod (h : ∀ i ∈ A, Moves S (fun x => u x i)) :
    Moves S (fun x => ∏ i ∈ A, u x i) := by
  induction A using Finset.induction_on with
  | empty => simpa using Moves.constant (n:=n) S 1
  | @insert i A hi ih =>
    simp only [prod_insert hi]
    exact (h i (mem_insert_self ..)).mult (ih fun j hj => h j (mem_insert_of_mem hj))

theorem term (G : Contact α) (h : ∀ i ∈ A, Moves S (fun x => u x i)) :
    Moves S (fun x => Polymer.term G (u x) A) := by
  by_cases hh : Fits G A
  · simp only [Polymer.term,hh,ite_true]; exact Moves.prod h
  simp only [Polymer.term,hh,ite_false]; exact Moves.constant _ _

theorem clear (a : Moves S P₀) : ContinuousOn (fun x => fixed (P₀ x)) S :=
  a.action (clear_regular n)

theorem moment (a : Moves S P₀) (o : Site n) (i l : Bool) :
    ContinuousOn (fun x => amplitude (P₀ x) o i l) S :=
  a.action ((moment_regular o i).mul (moment_regular o l)).neutralOnly

theorem project (a : Moves S P₀) (o : Site n) :
    Moves S (fun x => Test.project (P₀ x) o) :=
  (((Moves.constant S _).scale (a.moment o false false)).add
    ((Moves.constant S _).scale (a.moment o true true))).add
    ((Moves.constant S _).scale (a.moment o false true))

end Moves

end Coarse
end Plaquette
