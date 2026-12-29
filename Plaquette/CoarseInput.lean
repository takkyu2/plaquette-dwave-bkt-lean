module

public import Plaquette.CoarseFee
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Integrating a compatible selection gives a set factor for the larger contact distance. -/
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




def heatSet (j k : ℕ) (G : Contact α) (p : α → Packet n) (A : Finset α) :=
  evolve (part n j k) (term G p A)

theorem select_good (he : ∀ x ∈ A, ∀ y ∈ A, ¬G.hit x y → Far (apart j) (X₀ x) (X₀ y))
    (g : ∀ x ∈ A, Good s h j (X₀ x) (p x) (m x)) :
    Good s h j (region X₀ A) (term G p A) (flat m A) := by
  unfold term
  split
  · rename_i hf
    exact Good.prod g fun x hx y hy hxy => he _ hx _ hy fun h => hxy (hf _ hx _ hy h)
  exact (Good.zero ..).mono (prod_nonneg fun x hx => (g x hx).cost.nonneg)

theorem heat_total (j k : ℕ) (G : Contact α) (p : α → Packet n) (D : Finset α) :
    total (heatSet j k G p) D = evolve (part n j k) (gas G p D) := by
  rw [gas,map_sum]
  rfl

variable [DecidableEq α]

theorem heat_factor (hj : j ≤ k) (g : ∀ x ∈ D, Good s h j (X₀ x) (p x) (m x))
    (he : ∀ x ∈ D, ∀ y ∈ D, ¬G.hit x y → Far (apart j) (X₀ x) (X₀ y))
    (hk : ∀ x ∈ D, ∀ y ∈ D, G.hit x y → (graph (apart k) X₀).hit x y) :
    Factor (graph (apart k) X₀) D (heatSet j k G p) := by
  refine ⟨by rw [heatSet,term_empty,evolve_one],?_⟩
  intro A ha B hb hab
  have hh : Apart G A B := fun x hx y hy e => hab x hx y hy (hk x (ha hx) y (hb hy) e)
  have hon (U : Finset α) (hu : U ⊆ D) := select_good (A:=U) (G:=G)
    (fun _ hx _ hy => he _ (hu hx) _ (hu hy)) (fun _ hx => g _ (hu hx))
  rw [heatSet,hh.term]
  exact (hon A ha).on.factor_part hj (hon B hb).on (apart_region hab)

end Coarse
end Plaquette
