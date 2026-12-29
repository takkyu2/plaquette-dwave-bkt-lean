module

public import Plaquette.RackSum
public import Plaquette.PortSign
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Inclusions of finite sets of electronic modes, with the wedge signs fixed by the global order. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Cellar.Wire
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology Local Duo Beads
open scoped Matrix.Norms.Operator
variable {V E O J κ : Type} [DecidableEq V] [DecidableEq E] [DecidableEq O] [DecidableEq J]
  [Fintype J] [Fintype κ] [DecidableEq κ]
  {l : Levels} {d U γ β g r a b lam R : ℝ} {M : V → Tag J → Rep κ} {h : Family M}
  {A T : Finset V} {D I : Finset E} {v u : V} {e f : E} {z : E → ℂ} {w : V → ℂ}

variable {ι ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
open Matrix

namespace Lift
def entry (f : ι ↪ ρ) : Op ι →ₐ[ℝ] Op ρ :=
  (Wedge.embed ((Fintype.equivFin ι).symm.toEmbedding.trans f)).comp
    (Wedge.change (Fintype.equivFin ι) order Fin.val).push

theorem entry_up (f : ι ↪ ρ) (i : ι) :
    entry f (create order i) = create order (f i) := by
  rw [entry,AlgHom.comp_apply,Wedge.up _ order_injective Fin.val_injective,Wedge.create_eq]
  simp

theorem entry_tr (f : ι ↪ ρ) (A : Op ι) : entry f Aᵀ = (entry f A)ᵀ := by
  rw [entry,AlgHom.comp_apply,Signed.push_transpose,Wedge.trans]
  rfl

theorem entry_mode (f : ι ↪ ρ) (i : ι) (t : Bool) :
    entry f (modeOp t i) = modeOp t (f i) := by
  cases t <;> simp [modeOp,entry_up,entry_tr]

theorem entry_exp (f : ι ↪ ρ) (A : Op ι) : entry f (exp A) = exp (entry f A) := by
  exact map_exp (entry f) (entry f).toLinearMap.continuous_of_finiteDimensional _

theorem follows (f : ι ↪ ρ) (e : Orb ↪ ι) :
    (entry f).comp (install e false).atSite = (install (e.trans f) false).atSite := by
  have he (i t) : entry f ((install e false).atSite (act1 t i)) =
      (install (e.trans f) false).atSite (act1 t i) := by
    rw [install_act,install_act,entry_mode]; rfl
  exact fock_ext Fin.val (fun i => he i false) (fun i => he i true)

end Lift

end Cellar.Wire
end Plaquette
