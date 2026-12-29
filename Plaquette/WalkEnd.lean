module

public import Plaquette.Stride
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Specialize product propagation to a family of complex matrices and the terminal Möbius trace. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Beads
open Filter Topology Harmonic Seed.Coat
variable {E V : Type} [Fintype E] [DecidableEq E] [DecidableEq V]
  {A D I : Finset E} {U T : Finset V} {ends : E → Finset V}
  {F G : (E → ℂ) → ℂ} {a b : Freq E → ℂ} {C L c R ξ δ ε x : ℝ} {k : ℕ}

open Matrix NormedSpace
open scoped Matrix.Norms.Operator
variable {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]

abbrev Batch (E κ : Type) := Finset E → CM κ

omit [Fintype E] [DecidableEq E] in
def readEnd (I : Finset E) : Batch E κ →ₗ[ℂ] ℂ where
  toFun X := mob (fun U => (X U).trace) I
  map_add' X Y := by simp [mob,mul_add,sum_add_distrib]
  map_smul' z X := by
    simp only [mob,Pi.smul_apply,trace_smul,smul_eq_mul,mul_sum,RingHom.id_apply]
    exact sum_congr rfl fun _ _ => mul_left_comm ..

omit [DecidableEq E] [Nonempty κ] in
theorem batch_exp (K : Batch E κ) (U : Finset E) :
    exp K U = exp (K U) :=
  map_exp (Pi.evalRingHom (fun _ : Finset E => CM κ) U) (continuous_apply U) _

omit [DecidableEq E] in
theorem trace_spent {P : ℝ → Batch E κ → ℝ → Prop} {K W X : Batch E κ}
    {a r d : ℝ} (h : Propagate P K W r c) (hx : P 0 X a) (hd : 0 ≤ d)
    (hf : ∀ Y b, P 1 Y b → ‖mob (fun U => (Y U).trace) I‖ ≤ b*d) :
    ‖mob (fun U => (exp (K U + W U)*X U).trace) I‖ ≤ Real.exp (r+c)*a*d := by
  have hh := h.finish hx (readEnd I (κ:=κ)).continuous_of_finiteDimensional hd hf
  erw [show exp (K+W) = (fun U => exp (K U + W U)) from funext fun U => batch_exp (K+W) U] at hh
  exact hh

end Beads
end Plaquette
