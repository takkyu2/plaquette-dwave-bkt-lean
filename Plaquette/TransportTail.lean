module

public import Plaquette.TransportGas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Transport the complete high part using equality only on input slots whose new labels are contained in the requested output. -/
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


variable [DecidableEq α] {p' u' : α → Packet n} {w' : α → ℂ}
    {f g : Finset α → Packet n} {ψ : Face n}

theorem transport_result (j k : ℕ) (L : α → Label n)
    (hl : ∀ x ∈ D, Y₀ x ⊆ X → p' x = shiftBy ψ (p x) ∧
      u' x = shiftBy ψ (u x) ∧ w' x = w x) :
    errorGas j k D L Y₀ p' u' w' X = shiftBy ψ (errorGas j k D L Y₀ p u w X) := by
  unfold errorGas nonlinear packUp press
  rw [map_sum]
  refine sum_congr rfl fun A ha => ?_
  obtain ⟨ha,he⟩ := mem_filter.mp ha
  have h (x : α) (hx : x ∈ A) := hl x ((mem_zones.mp ha).1 hx)
    (fun y hy => he ▸ mem_region.mpr ⟨x,hx,hy⟩)
  apply transport_higher _ (fun x hx => (h x hx).2.2)
  intro U hu
  exact transport_survivors (fun _ hx => (h _ (hu hx)).1) (fun _ hx => (h _ (hu hx)).2.1) _ _ _

end Coarse
end Plaquette
