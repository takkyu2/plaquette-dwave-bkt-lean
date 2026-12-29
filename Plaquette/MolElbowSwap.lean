module

public import Plaquette.MolLinePass
public import Plaquette.MolLineAdjoint
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Covariance with an arbitrary permutation of vertex-dependent insertions. -/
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
variable (B₀ : Rig V J ρ) (τ : Equiv.Perm V)

theorem pass_stream (P : Tuning) (A : Finset V) (F R : V → ℕ → Tag J)
    (hr : ∀ v, R (τ v) = F v) :
    (swapBasis B₀ τ).push (sourceBlock P B₀.toEmbedding F A) =
      sourceBlock P B₀.toEmbedding R (τ.finsetCongr A) := by
  rw [source_real,source_real,map_smul,show (τ.finsetCongr A).card=A.card from card_map _]
  refine congrArg (_ • ·) (perm_pack τ A (swapBasis B₀ τ)
    (together_fixed P _ F).sep (together_fixed P _ R).sep ?_)
  intro v
  rw [together,← embed_insert,perm_cell,embed_insert,together,hr]

end Cellar.Wire
end Mol
end Plaquette
