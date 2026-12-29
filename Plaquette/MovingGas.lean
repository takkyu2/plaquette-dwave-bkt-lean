module

public import Plaquette.MovingSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The ratio and every subset coefficient are continuous on intervals where the scalar denominators stay nonzero. -/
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

variable {α : Type} {G : Contact α} {A B D : Finset α} {u : ℝ → α → Packet n}
    {w : ℝ → α → ℂ} {f : ℝ → Finset α → Packet n}


theorem continuous_sum {a : ℝ → α → ℂ} (h : ∀ i ∈ A, ContinuousOn (fun x => a x i) S) :
    ContinuousOn (fun x => ∑ i ∈ A, a x i) S := by
  induction A using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert i A hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem continuous_prod {a : ℝ → α → ℂ} (h : ∀ i ∈ A, ContinuousOn (fun x => a x i) S) :
    ContinuousOn (fun x => ∏ i ∈ A, a x i) S := by
  induction A using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert i A hi ih =>
    simp only [prod_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem continuous_gas (G : Contact α) (h : ∀ i ∈ A, ContinuousOn (fun x => w x i) S) :
    ContinuousOn (fun x => gas G (w x) A) S := by
  unfold gas
  apply continuous_sum
  intro U hu
  by_cases hh : Fits G U
  · simp only [term,hh,ite_true]
    exact continuous_prod (a:=w) fun _ hi => h _ (mem_powerset.mp hu hi)
  simp only [term,hh,ite_false]; exact continuousOn_const

variable [DecidableEq α]

theorem continuous_piece (hu : ∀ i ∈ D, ContinuousOn (fun x => w x i) S)
    (hn : ∀ x ∈ S, ∀ E ⊆ D, gas G (w x) E ≠ 0) (B : Finset α) (ha : A ⊆ D) :
    ContinuousOn (fun x => Polymer.piece G (w x) B A) S := by
  unfold Polymer.piece mob
  apply continuous_sum
  intro E he
  refine continuousOn_const.mul ?_
  have hs := (mem_powerset.mp he).trans ha
  exact (continuous_gas (A:=E\B) (w:=w) G (fun _ hi => hu _ (hs (sdiff_subset hi)))).div
    (continuous_gas (A:=E) (w:=w) G (fun _ hi => hu _ (hs hi))) (fun x hx => hn x hx E hs)

end Coarse
end Plaquette
