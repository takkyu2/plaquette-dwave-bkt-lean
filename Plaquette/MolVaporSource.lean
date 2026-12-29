module

public import Plaquette.MolVaporStep
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Uniform source and node bounds after embedding in an arbitrarily large Fock space. -/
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

open Coarse.Sky
open Plaquette.Cellar.Wire.Vapor
namespace Vapor
variable {m n x y K W₀ ε : ℝ} {f g₀ : ℝ → CM κ} {p q : ℝ → ℂ}

def sourceFee (P : Tuning) (K : ℝ) := 1 + K * ((strings P.p).card * (K^P.p*1))

theorem source_high (P : Tuning) (hK : 1 ≤ K) : 1 ≤ sourceFee P K := by
  unfold sourceFee
  exact le_add_of_nonneg_right (by positivity)

omit [DecidableEq V] [DecidableEq O]
theorem source (h : Board P σ J O x r K) (hK : 1 ≤ K)
    (L : Seating V J ρ) (v : V) (f : ℕ → Tag J) :
    Mat r (sourceFee P K) (fun t => plant L v ((vary P σ (x+t)).startD f)) := by
  let H (j : ℤ) := tint _ (ribbon (sourceAt (plate L v) f) j)
  have he (j : ℤ) : ‖H j‖ ≤ 1 := by
    refine (tint_short _).trans ?_
    simpa only [one_pow] using! stack_cost j.natAbs
      (fun i => source_cost (plate L v (f i)) (upwards j))
  have hj (j) (hj : j ∈ strings P.p) :=
    Mat.smul (bigger (scalar h.source j.natAbs) (pow_le_pow_right₀ hK ((mem_strings _).mp hj)))
      (Mat.const (he j))
  have hv := Mat.smul h.unit (Mat.sum hj)
  refine (hv.mono (le_add_of_nonneg_left zero_le_one)).congr ?_
  intro t
  rw [plant_eq,Tuning.startD,Tuning.sourceD,map_smul (embedCell L v),embed_insert]
  simp only [map_smul,insertD,bouquet,
    map_sum,H,Complex.coe_smul]
  rfl

theorem node [Nonempty J] (h : Board P σ J O x r K) (hl : Matches P.l P.U P.d)
    (L : Seating V J ρ) (v : V) :
    Mat r (cellFee P J K) (fun t => atNode (vary P σ (x+t)) L 1 v) := by
  refine (cell hl h.volt h.off (plate L v) ((seated L).back v)).congr ?_
  intro t
  rw [node_one,plant_eq,Tuning.trueCell,Intra.exact,Intra.exact,map_smul (embedCell L v),embed_actual]
  rfl

theorem marks (h : Board P σ J O x r K) (hK : 1 ≤ K)
    (L : Seating V J ρ) (F : V → ℕ → Tag J) (A : Finset V) :
    Mat r ((sourceFee P K)^A.card) (fun t => insertions (vary P σ (x+t)) L F A) :=
  Mat.ordered (fun i _ => source h hK L i (F i))

end Vapor

end Cellar.Wire
end Mol
end Plaquette
