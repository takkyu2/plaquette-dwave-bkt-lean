module

public import Plaquette.FrameChoice
public import Plaquette.PBlend
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Covariance of the nonlinear output at every label from the three families of slot amplitudes. -/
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


namespace Picture
variable (e : Picture n)

variable {p u : Slot n → Packet n} {w : Slot n → ℂ}

def Carries (j : ℕ) (F : Batch n) :=
  ∀ X ∈ labels n j, F (e.label X) = e.send (F X)

theorem error (k : ℕ) (hp : ∀ x ∈ slots n j, p (e.vertex x) = e.send (p x))
    (hu : ∀ x ∈ slots n j, u (e.vertex x) = e.send (u x))
    (hw : ∀ x ∈ slots n j, w (e.vertex x) = e.value (w x)) (X : Label n) :
    errorGas j k (slots n j) home (place j) p u w (e.label X) =
      e.send (errorGas j k (slots n j) home (place j) p u w X) := by
  have g : Preserves e.vertex (mid k home) := e.preserves_home _
  have h₁ : ∀ A ⊆ slots n j, input j k home p (e.vertex.finsetCongr A) =
      e.send (input j k home p A) := by
    intro A ha
    unfold input heatSet
    rw [(e.preserves_home (reach j)).term (A:=A) (u:=p) (τ:=e.send)
      (fun x hx => hp _ (ha hx)),e.commutes (e.keeps_part j k)]
  have h₂ := fun A ha => g.renew (A:=A) hu h₁ ha
  have h₃ := fun A ha => g.higher (A:=A) e.send_smul hw h₂ ha
  rw [e.all_slots] at h₃
  have h₄ := (e.preserves_place j (reach k)).pack (ℓ:=e.label) (L:=region (place j)) h₃
    (fun A _ => e.region_place j A) X
  rw [e.all_slots] at h₄
  exact h₄

end Picture

end Coarse
end Plaquette
