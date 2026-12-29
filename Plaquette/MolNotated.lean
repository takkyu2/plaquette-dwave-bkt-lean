module

public import Plaquette.MolLead
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Explicit real current weights of the normalized finite electronic trace. -/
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
variable (F : V → ℕ → Tag J)

def sourceBlock (P : Tuning) (L : Seating V J ρ) (F : V → ℕ → Tag J) (A : Finset V) :=
  pack A fun v => embedCell L v (P.startD (F v))

def pathNorm (κ : Type) [Fintype κ] (x : ℝ) (n : ℕ) : ℝ :=
  (Fintype.card κ:ℝ)⁻¹ * (Circle.I x 0 ^ n)⁻¹

def extract (D : Finset E) (j : Freq E) :=
  LineSeries.amplitude D (baseOp P L S (G.support D) D) (currentOp P G S L)
    (sourceBlock P L F (G.support D)) j * pathNorm (Fock ρ) (P.linkX O) D.card

omit [DecidableEq V] in
theorem source_tint (A : Finset V) :
    tint _ (sourceBlock P L F A) = insertions P L F A := by
  rw [sourceBlock,pack_map]; rfl

theorem path_cast (κ : Type) [Fintype κ] (x : ℝ) (n : ℕ) :
    (pathNorm κ x n:ℂ) = normConst κ x n := by simp [pathNorm,normConst]

variable [Fintype E]
omit [DecidableEq O] in
theorem extract_laurent (D : Finset E) :
    Laurent (packed P G S L F D) (fun j => extract P G S L F D j) := by
  intro z
  rw [packed,imageZ,field_coeff,← source_tint]
  exact ((LineSeries.expansion _ _ _ _ z).mul_right _).congr_fun fun j => by
    simp only [extract,Complex.ofReal_mul,path_cast,mul_assoc]

omit [DecidableEq O] in
theorem extract_local (D : Finset E) :
    LocalSeries D (packed P G S L F D) (fun j => extract P G S L F D j) := by
  apply LineSeries.away (extract_laurent P G S L F D)
  intro z w hz
  have ht : field P G S L 1 z (G.support D) D = field P G S L 1 w (G.support D) D := by
    rw [field_coeff,field_coeff,lineSum,lineSum]
    exact congrArg (_ + ·) (sum_congr rfl fun i hi => by rw [hz i hi])
  rw [packed,packed,imageZ,imageZ,ht]

end Cellar.Wire
end Mol
end Plaquette
