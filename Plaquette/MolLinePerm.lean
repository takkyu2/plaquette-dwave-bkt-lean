module

public import Plaquette.MolLineTime
public import Plaquette.MolLineTake
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Move all microscopic electronic modes by a signed Fock space basis change. -/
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

open Polymer
abbrev Rig (V J ρ : Type) := (V × Tag J × Orb) ≃ ρ
variable (B₀ : Rig V J ρ) (τ : Equiv.Perm V)

def shifted : Equiv.Perm ρ :=
  B₀.symm.trans ((τ.prodCongr (Equiv.refl _)).trans B₀)
def swapBasis := Wedge.change (shifted B₀ τ) order order

omit [DecidableEq V] [DecidableEq J] [Fintype J] [Fintype ρ] [DecidableEq ρ] in
theorem shifted_act (v : V) (i : Tag J × Orb) :
    shifted B₀ τ (B₀ (v,i)) = B₀ (τ v,i) := by simp [shifted]

omit [DecidableEq V] in
theorem perm_cell (v : V) (Y : Sq (Room J)) :
    (swapBasis B₀ τ).push (embedCell B₀.toEmbedding v Y) = embedCell B₀.toEmbedding (τ v) Y := by
  have h : (swapBasis B₀ τ).push.comp (embedCell B₀.toEmbedding v) =
      embedCell B₀.toEmbedding (τ v) := by
    apply fock_ext order
    · intro i
      rw [AlgHom.comp_apply,embedCell,embedCell,Lift.entry_up,Lift.entry_up,swapBasis,
        Wedge.up _ order_injective order_injective]
      exact congrArg (create order) (shifted_act B₀ τ v i)
    intro i
    rw [AlgHom.comp_apply,embedCell,embedCell,Lift.entry_tr,Lift.entry_tr,Lift.entry_up,
      Lift.entry_up,Signed.push_transpose,swapBasis,Wedge.up _ order_injective order_injective]
    exact congrArg (fun x => (create order x)ᵀ) (shifted_act B₀ τ v i)
  exact DFunLike.congr_fun h Y

omit [DecidableEq V] in
theorem perm_plate (v : V) (i : Tag J) (Y : Op Orb) :
    (swapBasis B₀ τ).push ((plate B₀.toEmbedding v i).atSite Y) =
      (plate B₀.toEmbedding (τ v) i).atSite Y := by
  rw [← insert_plate,perm_cell,insert_plate]

omit [DecidableEq V] in
theorem perm_forward (u v : V) (i j : Tag J) :
    (swapBasis B₀ τ).push (forward (plate B₀.toEmbedding u i) (plate B₀.toEmbedding v j)) =
      forward (plate B₀.toEmbedding (τ u) i) (plate B₀.toEmbedding (τ v) j) := by
  simp only [forward,shaft,map_sum,map_smul,map_mul,perm_plate]
  rfl
end Cellar.Wire
end Mol
end Plaquette
