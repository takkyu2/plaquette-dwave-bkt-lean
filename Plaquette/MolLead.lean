module

public import Plaquette.MolLyric
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Separate the homogeneous scalar shift from the directed hopping matrix on each graph edge. -/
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

def edgeShift (P : Tuning) (S : Shifts J O) :=
  ∑ o : O, ∑ _ : Tag J, (-P.β)*(P.g^2*((P.lam*Intra.unitJ J)^2*(-outside P.l (S.kind o) P.γ)))

def hopLead (P : Tuning) (J : Type) [Fintype J] := (-P.β)*(P.g*(P.lam*Intra.unitJ J))

def currentOp (e : E) := hopLead P J • ∑ o, ∑ i,
  forward (plate L (G.src e) i) (plate L (G.dst e) (S.image o i))

def baseOp (P : Tuning) (L : Seating V J ρ)
    (S : Shifts J O) (A : Finset V) (D : Finset E) :=
  (∑ v ∈ A, embedCell L v (P.trueCell J)) +
    (∑ _ ∈ D, edgeShift P S) • (1:Sq (Fock ρ))

omit [DecidableEq E] [DecidableEq O] in
theorem edge_one (z : E → ℂ) (e : E) :
    pieceAt P G S L z 1 e = stepDir (currentOp P G S L e) (z e) +
      edgeShift P S • (1:CM (Fock ρ)) := by
  have hu (i j : Tag J) := tilt_hop ((seated L).cross (G.diff e) i j) (z e)
  simp only [pieceAt,partE,external,Pi.one_apply,one_mul,pencil_one,single,S.cross,hu,currentOp,stepDir,
    edgeShift,hopLead,transpose_sum,transpose_smul,map_sum,map_smul,smul_sum,sum_smul,
    ← sum_add_distrib]
  refine sum_congr rfl fun o _ => sum_congr rfl fun i _ => ?_
  simp only [mul_smul,smul_add,smul_comm (Complex.exp _)]

omit [DecidableEq E] [DecidableEq O] in
theorem field_coeff (A : Finset V) (D : Finset E) (z : E → ℂ) :
    field P G S L 1 z A D = lineSum (baseOp P L S A D) (currentOp P G S L) D z := by
  rw [field_sum,lineSum]
  simp only [node_one,plant_eq,edge_one,sum_add_distrib,baseOp,map_add,map_sum,map_smul,map_one,
    sum_smul]
  rw [add_comm (∑ e ∈ D, stepDir _ _),add_assoc]

end Cellar.Wire
end Mol
end Plaquette
