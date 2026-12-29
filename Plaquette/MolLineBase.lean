module

public import Plaquette.MolLineSite
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Kirchhoff selection for a general insertion in the microscopic trace. -/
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

variable {B K W₀ : Finset E}
variable (P : Tuning) (G : RouteMap V E) (S : Shifts J O) (L : Seating V J ρ)

open Harmonic
variable [Fintype E] {j : Freq E} {k : ℤ}

omit [DecidableEq E] [Fintype E] in
theorem count_block (v u : V) : Commute (localN (plate L v)) (embedCell L u (P.trueCell J)) := by
  by_cases he : v=u
  · subst u
    have hn : embedCell L v (localN (chair J)) = localN (plate L v) := by
      simp only [localN,N,map_sum,insert_plate]
    rw [← hn]
    exact (P.autonomous J).map _
  exact numbers_away (active_here P L u).away (mt mem_singleton.mp he)

omit [DecidableEq E] [DecidableEq O] [Fintype E] in
theorem count_base (v : V) (A : Finset V) (D : Finset E) :
    Commute (localN (plate L v)) (baseOp P L S A D) :=
  (Commute.sum_right _ _ _ fun u _ => count_block P L v u).add_right
    ((Commute.one_right _).smul_right _)

def ticket (D : Finset E) (j : Freq E) : Sq (Fock ρ) →ₗ[ℝ] ℝ :=
  LineSeries.read D (baseOp P L S (G.support D) D) (currentOp P G S L) j

def balance (G : RouteMap V E) (j : Freq E) (v : V) :=
  LineSeries.flux univ j (dropV G v)

omit [DecidableEq O] in
theorem require_charge {Y : Sq (Fock ρ)} {c : ℝ}
    (h : lie (localN (plate L v)) Y = c • Y)
    (hj : ticket P G S L D j Y ≠ 0) : balance G j v = c :=
  LineSeries.select (number_real _) (count_base P S L v _ _)
    (fun e _ => count_current P G S L v e) h hj
end Cellar.Wire
end Mol
end Plaquette
