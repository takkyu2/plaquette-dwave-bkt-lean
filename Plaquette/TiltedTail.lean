module

public import Plaquette.TiltedPlan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The enlarged support of every preceding input is controlled by its destination, including the scalar terms. -/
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

variable {s h b r M N : ℝ} {I : Flow n} {f g φ ψ : Face n} {U : Test.Z n}
    {T : Tagged n → ℂ}

variable {D : Background n} {G : Batch n} {v : State n} {Y₀ : Label n}

namespace Background
variable (a : D.CanLift s h j) (m : D.Matches s j (v.raw j) G)
    (z : Zoom n j k b) (hd : 1 ≤ D.radius) (hr : D.remote k Y) (hu : D.lifted s k Y ψ)

theorem recover_reach {v : Slot n} (hx : v ∈ slots n j) (he : place j v ⊆ Y) :
    reaches j v.1 Y := fun x hx' => ((place_move v hx).cover x hx').mono le_rfl he

include a m z hd hr hu

theorem tilted_tail :
    (D.tilted s h j k v G).tail j k Y = shiftBy ψ ((reference j k v).tail j k Y) := by
  apply transport_result
  intro x hx he
  have ha := mem_slots.mp hx
  have hv := recover_reach hx he
  have h₁ := hr.before hd z hv
  have h₂ := hu.before z hv
  obtain ⟨X,_|o⟩ := x
  · exact ⟨m X ha h₁ _ h₂,tilted_left a m ha h₁ h₂ k,tilted_cash _ _ _ _ _ h₁⟩
  exact ⟨(map_zero _).symm,tilted_give a ha h₁ h₂ _ _ _ o,rfl⟩

theorem tilted_linear :
    press (place j) ((D.tilted s h j k v G).output j k) (slots n j) Y =
    shiftBy ψ (press (place j) ((reference j k v).output j k) (slots n j) Y) := by
  rw [press,press,map_sum]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  have ha := mem_slots.mp hx
  have hv := recover_reach hx he.subset
  have h₁ := hr.before hd z hv
  have h₂ := hu.before z hv
  obtain ⟨X,_|o⟩ := x
  · exact tilted_left a m ha h₁ h₂ k
  exact tilted_give a ha h₁ h₂ _ _ _ o
end Background

end Coarse
end Plaquette
