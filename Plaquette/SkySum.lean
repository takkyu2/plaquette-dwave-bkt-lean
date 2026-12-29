module

public import Plaquette.SkyJet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Holomorphic evaluation of products, moments, and the quadratic projection. -/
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

namespace Jet
variable {α : Type} {A : Finset α} {u : ℂ → α → Packet n}

theorem sum (h : ∀ i ∈ A, Jet S (fun x => u x i)) :
    Jet S (fun x => ∑ i ∈ A, u x i) := by
  induction A using Finset.induction_on with
  | empty => simpa using Jet.constant (n:=n) S 0
  | @insert i A hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem prod (h : ∀ i ∈ A, Jet S (fun x => u x i)) :
    Jet S (fun x => ∏ i ∈ A, u x i) := by
  induction A using Finset.induction_on with
  | empty => simpa using Jet.constant (n:=n) S 1
  | @insert i A hi ih =>
    simp only [prod_insert hi]
    exact (h i (mem_insert_self ..)).mult (ih fun j hj => h j (mem_insert_of_mem hj))

theorem term (G : Contact α) (h : ∀ i ∈ A, Jet S (fun x => u x i)) :
    Jet S (fun x => Polymer.term G (u x) A) := by
  by_cases hh : Fits G A
  · simp only [Polymer.term,hh,ite_true]; exact Jet.prod h
  simp only [Polymer.term,hh,ite_false]; exact Jet.constant _ _

theorem clear (a : Jet S P₀) : DifferentiableOn ℂ (fun x => fixed (P₀ x)) S :=
  a.action _

theorem moment (a : Jet S P₀) (o : Site n) (i l : Bool) :
    DifferentiableOn ℂ (fun x => amplitude (P₀ x) o i l) S :=
  a.action _

theorem project (a : Jet S P₀) (o : Site n) :
    Jet S (fun x => Test.project (P₀ x) o) :=
  (((Jet.constant S _).scale (a.moment o false false)).add
    ((Jet.constant S _).scale (a.moment o true true))).add
    ((Jet.constant S _).scale (a.moment o false true))

end Jet


end Coarse.Sky
end Plaquette
