module

public import Plaquette.SkyGas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Assembling a finite analytic combination on the domain of nonzero denominators. -/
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


variable [DecidableEq α]

theorem jet_renew (G : Contact α) (hu : ∀ i ∈ D, Jet S (fun x => u x i))
    (hf : ∀ E ⊆ D, Jet S (fun x => f x E)) (ha : A ⊆ D) :
    Jet S (fun x => Polymer.renew G (f x) (u x) A) :=
  (Jet.prod (u:=u) (A:=solo G A) (fun _ hi => hu _ (ha (solo_sub _ _ hi)))).mult
    (hf _ ((rest_sub G A).trans ha))

theorem jet_higher (hu : ∀ i ∈ D, DifferentiableOn ℂ (fun x => w x i) S)
    (hn : ∀ x ∈ S, ∀ E ⊆ D, gas G (w x) E ≠ 0)
    (hf : ∀ E ⊆ D, Jet S (fun x => f x E)) (ha : A ⊆ D) :
    Jet S (fun x => higher G D (w x) (f x) A) := by
  unfold higher fuse
  apply Jet.sum
  intro U hu'
  apply Jet.sum
  intro V hv
  by_cases he : U∪V = A
  · by_cases hh : 2 ≤ U.card + V.card
    · simp only [he,hh,ite_true]
      exact (hf _ ((mem_powerset.mp hu').trans ha)).scale
        (jet_piece hu hn (fringe G D U) ((mem_powerset.mp hv).trans ha))
    simp only [he,hh,ite_true,ite_false]
    exact Jet.constant _ _
  simp only [he,ite_false]
  exact Jet.constant _ _

omit [DecidableEq α] in
theorem jet_pack {β : Type} [DecidableEq β] (G : Contact α) (L : Finset α → β)
    (hf : ∀ E ⊆ D, Jet S (fun x => f x E)) (Y : β) :
    Jet S (fun x => packUp G D L (f x) Y) :=
  Jet.sum fun _ he => hf _ (mem_zones.mp (mem_filter.mp he).1).1


end Coarse.Sky
end Plaquette
