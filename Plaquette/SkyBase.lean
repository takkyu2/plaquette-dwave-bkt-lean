module

public import Plaquette.SkyHigh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Analyticity at every slot of the extraction rule. -/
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

def Route (S : Set ℂ) (j : ℕ) (p : ℂ → Batch n) :=
  ∀ X ∈ labels n j, Jet S (fun x => p x X)

variable (hp : Route S j p) (hr : DifferentiableOn ℂ f₀ S)

include hp
theorem Route.mono (he : W ⊆ S) : Route W j p :=
  fun X hx => (hp X hx).mono he

theorem Route.tensor (k : ℕ) (o : Site n) (i l : Bool) :
    DifferentiableOn ℂ (fun x => Coarse.tensor j k (p x) o i l) S := by
  unfold Coarse.tensor atSite
  apply jet_sum
  intro X hx
  by_cases hh : valid j X o
  · simp only [funded,hh,ite_true,axisWeight]
    exact (differentiableOn_const _).mul (((hp X hx).roll_on _ _).moment _ _ _)
  simp only [funded,hh,ite_false]
  exact (differentiableOn_const _)

include hr
omit hp in
theorem jet_stripe (j : ℕ) (X : Label n) :
    Jet S (fun x => stripe j (f₀ x) X) := by
  by_cases hx : ∃ o, X = {o}
  · obtain ⟨o,rfl⟩ := hx
    simp only [stripe,single_value,mode]
    exact (Jet.constant _ _).scale hr
  simp only [stripe,single_nil _ hx]
  exact Jet.constant _ _

theorem Route.source (k : ℕ) (hx : X ∈ labels n j) :
    Jet S (fun x => (basic j k (p x) (f₀ x)).source X) :=
  (hp X hx).add (jet_stripe hr j X)

theorem Route.cash (k : ℕ) (hx : X ∈ labels n j) :
    DifferentiableOn ℂ (fun x => (basic j k (p x) (f₀ x)).cash j X) S := by
  unfold Plan.cash
  by_cases ht : tiles j X ≤ 1
  · simp only [ht,ite_true]; exact ((hp.source hr k hx).roll_on j k).clear
  simp only [ht,ite_false]; exact (differentiableOn_const _)

theorem Route.give (k : ℕ) (hx : X ∈ labels n j) (o : Site n) :
    Jet S (fun x => funded j (basic j k (p x) (f₀ x)).give X o) := by
  by_cases ht : valid j X o
  · simp only [funded,ht,ite_true]
    exact ((((hp X hx).roll_on j k).project o).add (jet_stripe hr k X)).scale (differentiableOn_const _)
  simp only [funded,ht,ite_false]; exact Jet.constant _ _

theorem Route.left (k : ℕ) (hx : X ∈ labels n j) :
    Jet S (fun x => (basic j k (p x) (f₀ x)).left j k X) := by
  unfold Plan.left
  refine (((hp.source hr k hx).roll_on j k).sub ((Jet.constant _ _).scale
    (hp.cash hr k hx))).sub ?_
  exact Jet.sum fun o _ => hp.give hr k hx o


end Coarse.Sky
end Plaquette
