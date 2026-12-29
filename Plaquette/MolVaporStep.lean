module

public import Plaquette.MolVaporMap
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Off-diagonal hopping costs including imaginary angular shifts. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Plaquette.Cellar
open Plaquette.Cellar.Wire

namespace Cellar.Wire
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology Plaquette.Mol.Cellar.Duo Beads
open scoped Matrix.Norms.L2Operator
variable {V E O J κ : Type} [DecidableEq V] [DecidableEq E] [DecidableEq O] [DecidableEq J]
  [Fintype J] [Fintype κ] [DecidableEq κ]
  {l : Levels} {d U γ β g r a b lam R : ℝ} {M : V → Tag J → Rep κ} {h : Family M}
  {A T : Finset V} {D I : Finset E} {v u : V} {e f : E} {z : E → ℂ} {w : V → ℂ}

variable {ι ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
open Matrix

variable {L : Seating V J ρ} {X W : V → Sq (Room J)} {Y Z : CM (Fock ρ)}

variable [Fintype O] {G : RouteMap V E} {S : Shifts J O} {P : Tuning} {δ σ : ℝ}
  {f₀ : ℕ → Tag J} {F : V → ℕ → Tag J} {s : V → Seen (Tag J)}
  {C : Batch E (Fock ρ)} {t θ : ℝ} {Q : Sq (Fock ρ × Bool)}

open Coarse.Sky
open Plaquette.Cellar.Wire.Vapor
namespace Vapor
variable {m n x y K W₀ ε : ℝ} {f g₀ : ℝ → CM κ} {p q : ℝ → ℂ}

def stepFee (P : Tuning) (J O : Type) [Fintype J] [Fintype O] :=
  Real.exp 2 * (|hopLead P J| * (Fintype.card O * (Fintype.card (Tag J) * 8))) * 2

omit [DecidableEq O] [DecidableEq E]
theorem forward_le (D H : Rep κ) : ‖forward D H‖ ≤ 8 := by
  have hh (i : Mol.Channel) : ‖shaft D H i true false‖ ≤ 2 := by
    rw [shaft,norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (product_le (arm_cost ..) (arm_cost ..)) (abs_nonneg _)).trans
      (by norm_num)
  exact (sum_norm hh).trans (by norm_num [Mol.Channel])

omit [DecidableEq J] in
theorem step_bound (P : Tuning) (G : RouteMap V E) (S : Shifts J O) (L : Seating V J ρ)
    (hz : band2 z) (e : E) : ‖stepDir (currentOp P G S L e) (z e)‖ ≤ stepFee P J O := by
  have hc : ‖currentOp P G S L e‖ ≤ |hopLead P J| * (Fintype.card O * (Fintype.card (Tag J) * 8)) :=
    by_scale le_rfl (sum_norm fun _ => sum_norm fun _ => forward_le _ _)
  have h₁ := (tint_short _).trans hc
  have h₂ := (tint_short _).trans ((norm_tr _).le.trans hc)
  have ht := (norm_nonneg _).trans hc
  have hv := abs_le.mp (hz e)
  unfold stepDir stepFee
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,norm_smul,Complex.norm_exp,Complex.norm_exp,Complex.neg_re,mul_two]
  exact add_le_add (mul_le_mul (Real.exp_le_exp.mpr hv.2) h₁ (norm_nonneg _) (by positivity))
    (mul_le_mul (Real.exp_le_exp.mpr (by linarith)) h₂ (norm_nonneg _) (by positivity))

theorem step (h : Board P σ J O x r K) (G : RouteMap V E) (S : Shifts J O) (L : Seating V J ρ)
    (hz : band2 z) (e : E) :
    Mat r (stepFee P J O + K*1) (fun t => pieceAt (vary P σ (x+t)) G S L z 1 e) := by
  refine ((Mat.const (step_bound P G S L hz e)).add
    (Mat.smul h.shift (Mat.const (norm_one (α:=CM (Fock ρ))).le))).congr ?_
  intro t
  rw [edge_one,share_paid,Complex.coe_smul];rfl

end Vapor

end Cellar.Wire
end Mol
end Plaquette
