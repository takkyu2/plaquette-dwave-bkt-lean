module

public import Plaquette.MolRackChart
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Vertex and edge contributions to the exponent, for arbitrary complex activations. -/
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

variable [Fintype O]
variable (h : Family M) (l : Levels) (U d γ lam g β : ℝ) (w : V → ℂ) (z : E → ℂ)

def partV (v : V) := (-β) • localH h l U d γ g v (w v)
def partE (e : E) := (-β) • ∑ o, ∑ i, (external h l U d γ lam (G.src e) (G.dst e)
  i (S.image o i) (z e) (w (G.src e)*w (G.dst e))).total M g

omit [DecidableEq E] [DecidableEq O] in
theorem background_sum (A : Finset V) (D : Finset E) :
    background G S h l U d γ lam g β w z A D =
      (∑ v ∈ A, partV h l U d γ g β w v) + ∑ e ∈ D, partE G S h l U d γ lam g β w z e := by
  rw [background,exponent,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  rw [← sum_attach D (partE G S h l U d γ lam g β w z)]
  simp only [circuit,Fintype.sum_prod_type,partV,partE,localH,← smul_sum,sum_add_distrib]
  rw [← sum_attach A (fun v => ∑ p, (internal h l U d γ v (w v) p).total M g)]
  rw [← add_assoc,smul_add _ (_+_)]
  rfl

end Cellar.Wire
end Mol
end Plaquette
