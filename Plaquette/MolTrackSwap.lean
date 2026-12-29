module

public import Plaquette.MolTrackShifts
public import Plaquette.MolLinePass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The full molecular link is independent of the direction chosen for its indexing. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Plaquette.Cellar

namespace Track
open Plaquette.Track Plaquette.Mol.Cellar Plaquette.Mol.Cellar.Wire Square Beads Harmonic
open Plaquette.Cellar.Wire (RouteMap)
variable {n r m q : ℕ} {a b : Bool} {x y : Site n} {i j : Fin (r+1)}

variable {e f : Bond n} {p t : Leg n r} {u v : Point n r}

variable (hr : 2 ≤ r) {w : Freq (Leg n r)} {z : Current n}

open Coarse Seed.Pool Seed.Coat Polymer
variable {π₀ : Picture n}

namespace Primal
variable (T : Primal π₀)

open Matrix Plaquette.Lattice Crown Tensor
variable {ρ : Type} [Fintype ρ] [DecidableEq ρ]
  (B₀ : Rig (Point n r) (Plaquette.Track.Label m) ρ) (P : Tuning)

def invert (m : ℕ) : Equiv.Perm (Copy m) :=
  ⟨fun i => (i.1,-i.2),fun i => (i.1,-i.2),fun i => by simp,fun i => by simp⟩

theorem twice (i o : Copy m) :
    (allShifts m).image (invert m o) ((allShifts m).image o i) = i :=
  (translate o).left_inv i

def linkSum (v u : Point n r) :=
  ∑ o, ∑ i, forward (plate B₀.toEmbedding v i)
    (plate B₀.toEmbedding u ((allShifts m).image o i))

theorem switch (v u : Point n r) :
    (linkSum B₀ v u)ᵀ = linkSum B₀ u v := by
  simp only [linkSum,transpose_sum,forward_tr]
  conv_rhs => rw [← Equiv.sum_comp (invert m)]
  refine sum_congr rfl fun o _ => ?_
  conv_rhs => rw [← Equiv.sum_comp ((allShifts m).image o)]
  simp only [twice]

theorem change_current (p : Leg n r) :
    (swapBasis B₀ (T.vertex r)).push
      (currentOp P (layout n hr) (allShifts m) B₀.toEmbedding p) =
    if T.rev p.1 then (currentOp P (layout n hr) (allShifts m) B₀.toEmbedding (T.path r p))ᵀ
      else currentOp P (layout n hr) (allShifts m) B₀.toEmbedding (T.path r p) := by
  have he (p : Leg n r) : currentOp P (layout n hr) (allShifts m) B₀.toEmbedding p =
      hopLead P (Plaquette.Track.Label m) • linkSum B₀ (start p) (finish p) := rfl
  have hq (u v : Point n r) : (swapBasis B₀ (T.vertex r)).push (linkSum B₀ u v) =
      linkSum B₀ (T.vertex r u) (T.vertex r v) := by
    simp only [linkSum,map_sum,perm_forward]
  rw [he,he,map_smul,hq,T.start_v,T.finish_v]
  cases h : T.rev p.1 <;> simp [transpose_smul,switch]

end Primal

end Track
end Mol
end Plaquette
