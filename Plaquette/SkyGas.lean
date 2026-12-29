module

public import Plaquette.SkySum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Analyticity of the scalar gas and its local quotients. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Coarse.Sky
open scoped Classical
open Polymer Test
open Height hiding flat

variable {n j k d m : ℕ} {X Y : Label n} {o x y : Site n}
    {P Q : Packet n} {F G : Batch n} {i l : Bool} {t u : ℝ}
    {a s h b r M N ρ E R T U V : ℝ} {z : ℂ} {v : State n} {D₀ : Background n}

variable {S W : Set ℂ} {P₀ Q₀ : ℂ → Packet n} {c : ℂ → ℂ}
    {p : ℂ → Batch n} {f₀ : ℂ → ℂ}

variable {α : Type} {G : Contact α} {A B D : Finset α} {u : ℂ → α → Packet n}
    {w : ℂ → α → ℂ} {f : ℂ → Finset α → Packet n}


theorem jet_sum {a : ℂ → α → ℂ} (h : ∀ i ∈ A, DifferentiableOn ℂ (fun x => a x i) S) :
    DifferentiableOn ℂ (fun x => ∑ i ∈ A, a x i) S := by
  induction A using Finset.induction_on with
  | empty => simp [(differentiableOn_const _)]
  | @insert i A hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem jet_prod {a : ℂ → α → ℂ} (h : ∀ i ∈ A, DifferentiableOn ℂ (fun x => a x i) S) :
    DifferentiableOn ℂ (fun x => ∏ i ∈ A, a x i) S := by
  induction A using Finset.induction_on with
  | empty => simp [(differentiableOn_const _)]
  | @insert i A hi ih =>
    simp only [prod_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem jet_gas (G : Contact α) (h : ∀ i ∈ A, DifferentiableOn ℂ (fun x => w x i) S) :
    DifferentiableOn ℂ (fun x => gas G (w x) A) S := by
  unfold gas
  apply jet_sum
  intro U hu
  by_cases hh : Fits G U
  · simp only [term,hh,ite_true]
    exact jet_prod (a:=w) fun _ hi => h _ (mem_powerset.mp hu hi)
  simp only [term,hh,ite_false]; exact (differentiableOn_const _)

variable [DecidableEq α]

theorem jet_piece (hu : ∀ i ∈ D, DifferentiableOn ℂ (fun x => w x i) S)
    (hn : ∀ x ∈ S, ∀ E ⊆ D, gas G (w x) E ≠ 0) (B : Finset α) (ha : A ⊆ D) :
    DifferentiableOn ℂ (fun x => Polymer.piece G (w x) B A) S := by
  unfold Polymer.piece mob
  apply jet_sum
  intro E he
  refine (differentiableOn_const _).mul ?_
  have hs := (mem_powerset.mp he).trans ha
  exact (jet_gas (A:=E\B) (w:=w) G (fun _ hi => hu _ (hs (sdiff_subset hi)))).div
    (jet_gas (A:=E) (w:=w) G (fun _ hi => hu _ (hs hi))) (fun x hx => hn x hx E hs)


end Coarse.Sky
end Plaquette
