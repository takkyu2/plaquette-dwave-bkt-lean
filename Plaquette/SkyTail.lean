module

public import Plaquette.SkyBase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Analyticity of the next remainder, with the real marginal coefficient frozen. -/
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

variable (hp : Route S j p) (t : ℝ)

include hp

theorem Route.survivors (k : ℕ) (A : Finset (Slot n)) (ha : A ⊆ slots n j) :
    Jet S (fun x => Coarse.survivors j k home (basal (basic j k (p x) t).source)
      ((basic j k (p x) t).output j k) A) := by
  unfold Coarse.survivors
  refine jet_renew _ ?_ ?_ ha
  · rintro ⟨X,_|o⟩ hx
    · exact hp.left (differentiableOn_const (↑t:ℂ)) k (mem_slots.mp hx)
    exact hp.give (differentiableOn_const (↑t:ℂ)) k (mem_slots.mp hx) o
  intro U hu
  apply Jet.roll_on
  apply Jet.term
  rintro ⟨X,_|o⟩ hx
  · exact hp.source (differentiableOn_const (↑t:ℂ)) k (mem_slots.mp (hu hx))
  exact Jet.constant _ _

theorem Route.tail (hn : ∀ x ∈ S, Solvent j k (p x) t) (Y : Label n) :
    Jet S (fun x => (basic j k (p x) t).tail j k Y) := by
  unfold Plan.tail errorGas nonlinear
  apply jet_pack
  intro A ha
  refine jet_higher ?_ hn (hp.survivors t k) ha
  rintro ⟨X,_|o⟩ hx
  · exact hp.cash (differentiableOn_const (↑t:ℂ)) k (mem_slots.mp hx)
  exact (differentiableOn_const _)

theorem Route.remainder (hn : ∀ x ∈ S, Solvent j k (p x) t) :
    Route S k (fun x => Coarse.remainder j k (p x) t) := by
  intro X _
  simp only [Coarse.remainder,Pi.add_apply]
  refine Jet.add ?_ (hp.tail t hn X)
  by_cases hx : X ∈ labels n j
  · simp only [restrictTo,hx,ite_true]; exact hp.left (differentiableOn_const (↑t:ℂ)) k hx
  simp only [restrictTo,hx,ite_false]
  exact Jet.constant _ _


end Coarse.Sky
end Plaquette
