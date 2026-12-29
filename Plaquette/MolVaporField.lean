module

public import Plaquette.MolVaporSource
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Extensive cost of the complex continuation of the exact electronic generator and source. -/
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
  {l : Levels} {d U γ β g r a b lam R : ℝ} {M : V → Tag J → Rep κ}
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

def fieldFee (P : Tuning) (J O : Type) [Fintype J] [Fintype O] (K : ℝ) :=
  2*cellFee P J K + (stepFee P J O + K*1)

def imageFee (P : Tuning) (J O : Type) [Fintype J] [Fintype O] (K : ℝ) :=
  Real.exp (fieldFee P J O K) * (sourceFee P K)^2

omit [DecidableEq O] [DecidableEq E]
variable [Nonempty J] (h : Board P σ J O x r K) (hK : 1 ≤ K) (hl : Matches P.l P.U P.d)
    (G : RouteMap V E) (S : Shifts J O) (L : Seating V J ρ)
    (F : V → ℕ → Tag J) (D : Finset E) (hz : band2 z)
include h hK hl hz

theorem generator :
    Mat r (D.card * fieldFee P J O K)
      (fun t => field (vary P σ (x+t)) G S L 1 z (G.support D) D) := by
  have ha := Mat.sum (D:=G.support D) (fun v _ => node h hl L v)
  have hb := Mat.sum (D:=D) (fun e _ => step h G S L hz e)
  refine ((ha.add hb).mono ?_).congr (fun t => (field_sum ..).symm)
  have hp : 0 ≤ cellFee P J K := by
    have := blockPrice_pos
    unfold cellFee fixedFee voltFee;positivity
  have he : ((G.support D).card:ℝ) ≤ 2*(D.card:ℝ) := by exact_mod_cast sites_card (G.sparse D)
  unfold fieldFee
  linarith only [mul_le_mul_of_nonneg_right he hp]

theorem image :
    Air.Box r (Fintype.card (Fock ρ) * (imageFee P J O K)^D.card)
      (fun t => imageZ (vary P σ (x+t)) G S L F (G.support D) D 1 z) := by
  have hh := (generator h hK hl G S L D hz).heat
  have he := (marks h hK L F (G.support D)).mono
    (pow_le_pow_right₀ (source_high P hK) (sites_card (G.sparse D)))
  have hu := (hh.mul he).read
  rw [Real.exp_nat_mul,pow_mul,← mul_pow] at hu
  exact hu

end Vapor

end Cellar.Wire
end Mol
end Plaquette
