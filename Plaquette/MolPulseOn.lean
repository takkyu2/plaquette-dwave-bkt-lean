module

public import Plaquette.MolPulsePrice
public import Plaquette.MolProgressTwin
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The active six-event sum equals the gated microscopic bond term. -/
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

def burst (P : Tuning) (G : RouteMap V E) (S : Shifts J O) (L : Seating V J ρ)
    (z : E → ℂ) (e : E) (on : Bool) :=
  ∑ o : O × Fin 6, ∑ i : Tag J, billRate P J S z e o •
    liftPair P L (G.src e) (G.dst e) i (S.image o.1 i) o.2 on

def pieceAt (P : Tuning) (G : RouteMap V E) (S : Shifts J O) (L : Seating V J ρ)
    (z : E → ℂ) (w : V → ℂ) :=
  partE G S (seated L) P.l P.U P.d P.γ P.lam P.g P.β w z

omit [DecidableEq E] [DecidableEq O] in
theorem burst_arrange (P : Tuning) (G : RouteMap V E) (S : Shifts J O) (L : Seating V J ρ)
    (z : E → ℂ) (e : E) (on : Bool) :
    burst P G S L z e on =
      ∑ o, ∑ i, strength P J • ∑ c, chargePrice P.l (S.kind o) P.γ (z e) c •
        liftPair P L (G.src e) (G.dst e) i (S.image o i) c on := by
  rw [burst,Fintype.sum_prod_type]
  refine sum_congr rfl fun o _ => ?_
  rw [sum_comm]
  simp only [billRate,mul_smul,Complex.coe_smul,smul_sum]

omit [DecidableEq V] in
theorem lift_active (P : Tuning) (L : Seating V J ρ) (v u : V)
    (i j : Tag J) (c : Fin 6) :
    liftPair P L v u i j c true = eventPair (seated L) P.l v u i j c := by
  simp only [liftPair,plant_eq,Tuning.moveCell,embed_board,event,ite_true,eventPair,onTag,map_mul]

omit [DecidableEq E] [DecidableEq O] in
theorem burst_on (P : Tuning) (G : RouteMap V E) (S : Shifts J O) (L : Seating V J ρ)
    (z : E → ℂ) (e : E) (hw : w (G.src e)*w (G.dst e) = 0) :
    pieceAt P G S L z w e = burst P G S L z e true := by
  rw [pieceAt,partE,burst_arrange]
  simp only [external,hw,pencil_zero,smul_sum,lift_active,across,S.cross,strength,Tuning.b,mul_smul,neg_smul]

end Cellar.Wire
end Mol
end Plaquette
