module

public import Plaquette.MolRackChart
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Holomorphy on the entire vertex space. -/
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

variable (G : RouteMap V E) (S : Shifts J O)

variable [Fintype V] [Fintype O] (h : Family M) (l : Levels) (U d γ lam g β : ℝ)

omit [DecidableEq E] [DecidableEq O] [DecidableEq V] [Fintype J] [DecidableEq J] in
theorem pencil_holo (M : V → Tag J → Rep κ) (x y : Slot V J) (a g : ℝ)
    (z : ℂ) (H B : CM κ) {f : (V → ℂ) → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ fun w => (pencil x y a z (f w) H B).total M g := by
  simp only [pencil,Line.total,Line.T,Line.level,Line.west,Line.east,← Complex.coe_smul]
  exact ((differentiable_const (g:ℂ)).smul
      ((hf.mul_const (a:ℂ)).smul (differentiable_const _))).add
    ((differentiable_const ((g^2:ℝ):ℂ)).smul ((differentiable_const (((a^2:ℝ):ℂ) • B)).add
      ((hf.pow 2).smul (differentiable_const _))))

omit [DecidableEq E] [DecidableEq O] in
theorem background_holo (z : E → ℂ) (A : Finset V) (D : Finset E) :
    Differentiable ℂ fun w => background G S h l U d γ lam g β w z A D := by
  simp only [background,exponent,← Complex.coe_smul]
  refine (differentiable_const ((-β:ℝ):ℂ)).smul ((differentiable_const _).add (Differentiable.fun_sum ?_))
  rintro (⟨v,p⟩ | ⟨e,o,i⟩) _
  · exact pencil_holo M _ _ _ _ _ _ _ (differentiable_apply _)
  exact pencil_holo M _ _ _ _ _ _ _ ((differentiable_apply _).mul (differentiable_apply _))

omit [DecidableEq V] in
theorem heat_read {X : (V → ℂ) → CM κ} (hx : Differentiable ℂ X) (Y : CM κ) :
    Differentiable ℂ (fun w => (exp (X w) * Y).trace) := by
  have he : Differentiable ℂ (exp : CM κ → CM κ) :=
    fun M => (exp_analytic (𝕂 := ℂ) M).differentiableAt
  exact (traceLinearMap κ ℂ ℂ).toContinuousLinearMap.differentiable.comp
    ((he.comp hx).mul (differentiable_const Y))

end Cellar.Wire
end Mol
end Plaquette
