module

public import Plaquette.MolChairPass
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The tracial product law on disjoint regions of the unprojected electron Fock space. -/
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

variable (L : Seating V J ρ) {Y X : CM (Fock ρ)}

theorem sector_keeps
    (hy : ∀ B, Commute (Lift.cm (Lift.entry (sectorIn L A)) B) Y) :
    ∀ v ∈ A, ∀ i, Keeps (plate L v i) Y := by
  intro v hv i B
  let p : Orb ↪ (↥A × Tag J × Orb) := (blockAt i).trans (blockAt ⟨v,hv⟩)
  specialize hy (tint _ ((install p i.1).atSite B))
  rw [Lift.cm_tint,← AlgHom.comp_apply (Lift.entry _) _,installation] at hy
  exact hy

theorem in_region (hx : Here (plate L) A X) :
    ∃ B, X = Lift.cm (Lift.entry (sectorIn L A)) B :=
  Lift.bicom _ fun W hw => hx.made W (sector_keeps L hw)

theorem trace_split (hx : Here (plate L) A X) (hy : Away (plate L) T Y) (hd : Disjoint A T) :
    (X*Y).trace = X.trace / (Fintype.card (Fock ρ):ℂ) * Y.trace := by
  have hY := sector_pass L (A:=A) (Y:=Y) (fun _ hv => hy _ (disjoint_left.mp hd hv))
  obtain ⟨B,rfl⟩ := in_region L hx
  have hh := trace_peel (Z:=1) (Lift.cm (Lift.entry (sectorIn L A))) B (fun _ => Commute.one_left _)
  rw [mul_one,Matrix.trace_one] at hh
  rw [trace_peel _ B (fun i => (hY i).symm),hh,mul_div_cancel_right₀ _ (by
    exact_mod_cast Fintype.card_ne_zero (α:=Fock ρ))]

end Cellar.Wire
end Mol
end Plaquette
