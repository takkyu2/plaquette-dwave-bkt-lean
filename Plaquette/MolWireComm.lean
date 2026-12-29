module

public import Plaquette.MolWireFee
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Complex centralizers for normal and anomalous weights, similarity and propagation. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Plaquette.Cellar
open Plaquette.Cellar.Wire

namespace Cellar
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology
open scoped Matrix.Norms.L2Operator
variable {ι κ α : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable {J : Type} [Fintype J] [DecidableEq J]
open scoped Kronecker

variable {l : Levels} {d U : ℝ}

variable {M : Tag J → Rep κ} {i j : Tag J} {A B : Op Orb} {X Y : Sq κ}

open Beads
variable {r t q γ w a b c u v s δ ε : ℝ} {p n : ℕ} {f : ℕ → Tag J}
  {D : Finset (Tag J)} {Y₁ Y₂ : Double J} {z : Seen (Tag J)}
  {E : Corner (Deck J) κ} {H : Sq κ}

variable {β g : ℝ}

namespace Wire
variable {D F : Rep κ} {z w' : ℂ} {C Z : CM κ}

theorem exp_pass (h : Commute C Z) : Commute (exp C) Z := h.exp_left

theorem exp_total (h : Commute C Z) : exp (C+Z) = exp C * exp Z :=
  Matrix.exp_add_of_commute _ _ h

theorem tilt_pass {Y : Sq κ} (h : Commute (tint κ (N F)) C) (z : ℂ)
    (hy : Commute (tint κ Y) C) : Commute (tilt F z Y) C := by
  rw [tilt,charged_eq,twist_eq]
  have he := h.smul_left z
  exact ((exp_pass he).mul_left hy).mul_left (exp_pass he.neg_left)

theorem tilt_other (h : Apart D F) (z : ℂ) (hx : Commute (D.atSite A) Y) :
    Commute (tint κ (D.atSite A)) (tilt F z Y) :=
  (tilt_pass (((h.right num_even A).map (tint κ)).symm) z (hx.map (tint κ)).symm).symm

def Keeps (D : Rep κ) (C : CM κ) := ∀ A, Commute (tint κ (D.atSite A)) C

end Wire

end Cellar
end Mol
end Plaquette
