module

public import Plaquette.ChairRoom
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! From commutation with the individual modes to the full included matrix algebra. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Cellar.Wire
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology Local Duo Beads
open scoped Matrix.Norms.L2Operator
variable {V E O J κ : Type} [DecidableEq V] [DecidableEq E] [DecidableEq O] [DecidableEq J]
  [Fintype J] [Fintype κ] [DecidableEq κ]
  {l : Levels} {d U γ β g r a b lam R : ℝ} {M : V → Tag J → Rep κ} {h : Family M}
  {A T : Finset V} {D I : Finset E} {v u : V} {e f : E} {z : E → ℂ} {w : V → ℂ}

variable {ι ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
open Matrix

theorem Lift.pass (p : ι ↪ ρ) {Y : CM (Fock ρ)}
    (hp : ∀ i t, Commute (tint _ (modeOp t (p i))) Y) (B : CM (Fock ι)) :
    Commute (cm (entry p) B) Y := by
  apply cm_comm
  intro A
  exact (fock_commute order ((tint _).comp (entry p)) Y (fun i => by
    rw [AlgHom.comp_apply,entry_up]; exact (hp i false).symm)
    (fun i => by rw [AlgHom.comp_apply,entry_tr,entry_up]; exact (hp i true).symm) A).symm

variable (L : Seating V J ρ) {Y X : CM (Fock ρ)}

omit [DecidableEq V] [DecidableEq J] [Fintype J] in
theorem keeps_mode {i : Tag J} (hy : Keeps (plate L v i) Y) (j : Orb) (t : Bool) :
    Commute (tint _ (modeOp t (L (v,i,j)))) Y := by
  specialize hy (act1 t j)
  rw [plate,install_act] at hy
  cases t <;> exact hy

omit [DecidableEq V] in
theorem dropIn_pass (hy : ∀ i, Keeps (plate L v i) Y) (B : CM (Room J)) :
    Commute (dropIn L v B) Y := by
  apply Lift.pass
  rintro ⟨i,j⟩ t
  exact keeps_mode L (hy i) j t

def sectorIn (A : Finset V) : (↥A × Tag J × Orb) ↪ ρ :=
  ⟨fun x => L (x.1.val,x.2), fun _ _ he =>
    Prod.ext (Subtype.ext (congrArg Prod.fst (L.injective he))) (Prod.mk.inj (L.injective he)).2⟩

theorem sector_pass (hy : ∀ v ∈ A, ∀ i, Keeps (plate L v i) Y)
    (B : CM (Fock (↥A × Tag J × Orb))) :
    Commute (Lift.cm (Lift.entry (sectorIn L A)) B) Y := by
  apply Lift.pass
  rintro ⟨v,i,j⟩ t
  exact keeps_mode L (hy v v.property i) j t

end Cellar.Wire
end Plaquette
