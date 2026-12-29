module

public import Plaquette.CoupledEnd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Test a local lift on atoms of orders one and two by taking real differences on the dual grid. -/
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

variable {s h b r M N : ℝ} {I : Flow n} {φ ψ : Face n} {U : Test.Z n}
    {T : Tagged n → ℂ}

variable {D : Background n} {G : Batch n} {v : State n} {Y₀ : Label n}

namespace Background
open Matrix

def turn (I : Flow n) (i : Bool) (x : Site n) :=
  if i then - I false x else I true x

theorem turn_rot (ψ : Face n) (i : Bool) (x : Site n) :
    turn (rot ψ) i x = ψ (x-step i) - ψ x := by
  cases i <;> simp [turn,rot,back_at]

theorem rot_of_turn (h : ∀ i, ψ (x-step i) - ψ x = s⁻¹*turn I i x) :
    ∀ i, rot ψ i x = s⁻¹ * I i x := by
  intro i
  cases i
  · have hh := h true
    simp [rot,back_at,turn] at hh ⊢
    linarith
  exact (turn_rot ψ false x).trans (h false)

theorem gentle_criterion (hh : 0 ≤ h)
    (h₁ : ∀ x, Near X (margin j) x → ∀ i, |turn (rot ψ) i x| ≤ h/2*(lengthR j)⁻¹)
    (h₂ : ∀ x, Near X (margin j) x → ∀ i l, |turn (rot ψ) i (x-step l) - turn (rot ψ) i x| ≤
        h/2*(lengthR j)⁻¹^2) :
    Gentle j X h ψ := by
  intro f p H
  induction H with
  | null => simp
  | @atom x hX is hl hu =>
    match is with
    | [] => simp at hl
    | [i] =>
      simpa [derivs,dot_along,sub_dotProduct,dot_eq,turn_rot] using h₁ x hX i
    | [i,l] =>
      simpa [derivs,dot_along,mulVec_sub,sub_dotProduct,dot_eq,turn_rot] using h₂ x hX i l
    | _::_::_::_ => simp at hu
  | add _ _ ih ig =>
    rw [add_dotProduct,mul_add]
    exact (abs_add_le ..).trans (add_le_add ih ig)
  | mul _ t ih =>
    rw [smul_dotProduct,smul_eq_mul,abs_mul,mul_left_comm (h/2)]
    exact mul_le_mul_of_nonneg_left ih (abs_nonneg _)
  | raise _ he ih =>
    exact ih.trans (mul_le_mul_of_nonneg_left he (by positivity))

end Background

end Coarse
end Plaquette
