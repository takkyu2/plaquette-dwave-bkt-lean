module

public import Plaquette.MolPulseGrowth
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! At full activation the electronic exponent and insertions are supported on the indicated region. -/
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

omit [DecidableEq V] in
theorem node_one (v : V) : atNode P L 1 v = plant L v (P.trueCell J) := by
  rw [atNode,partV,Pi.one_apply,local_one,plant_eq,Tuning.trueCell,Intra.exact,map_smul,
    embed_actual,map_smul]

omit [DecidableEq V] in
theorem active_here (v : V) : Here (plate L) {v} (plant L v (P.trueCell J)) := by
  rw [← node_one,atNode,partV,Pi.one_apply,local_one]
  exact (inside_here (seated L) (mem_singleton_self v) ..).scale _

omit [DecidableEq O] [DecidableEq E] in
theorem piece_here (e : E) (z : E → ℂ) : Here (plate L) (G.ends e) (pieceAt P G S L z 1 e) := by
  simp only [pieceAt,partE,external,Pi.one_apply,one_mul,pencil_one,single]
  have hv : G.src e ∈ G.ends e := by simp [RouteMap.ends]
  have hu : G.dst e ∈ G.ends e := by simp [RouteMap.ends]
  exact (Here.sum _ fun o _ => Here.sum _ fun i _ =>
    (((tilted_here (seated L) hv hu i (S.image o i) (z e)).scale _).scale _).add
      ((((Here.same _ _).scale _).scale _).scale _)).scale _

omit [DecidableEq E] [DecidableEq O] in
theorem field_full (z : E → ℂ) (hd : G.Contains A D) :
    Here (plate L) A (field P G S L 1 z A D) := by
  rw [field_sum]
  exact (Here.sum _ fun v hv => by
      rw [node_one]; exact (active_here P L v).more (singleton_subset_iff.mpr hv)).add
    (Here.sum _ fun e he => (piece_here P G S L e z).more (hd e he))

omit [DecidableEq E] [DecidableEq O] in
theorem field_enabled (z : E → ℂ) (hd : G.Contains A D) :
    field P G S L (enabled A) z A D = field P G S L 1 z A D := by
  rw [field_sum,field_sum]
  refine congrArg₂ (·+·) (sum_congr rfl fun v hv => ?_) (sum_congr rfl fun e he => ?_)
  · simp only [atNode,partV,enabled,ite_eq_left hv,Pi.one_apply]
  obtain ⟨hv,hu⟩ := RouteMap.sup hd he
  simp only [pieceAt,partE,enabled,ite_eq_left hv,ite_eq_left hu,Pi.one_apply]

end Cellar.Wire
end Mol
end Plaquette
