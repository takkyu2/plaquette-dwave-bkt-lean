module

public import Plaquette.MolVaporField
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Cancel ambient Fock dimension before passing through projection, the chain and the half-disk theorem. -/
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

def markedFee (P : Tuning) (J O : Type) [Fintype J] [Fintype O] (K : ℝ) :=
  imageFee P J O K * K

theorem marked_nn (P : Tuning) (J O : Type) [Fintype J] [Fintype O] (hK : 1 ≤ K) :
    0 ≤ markedFee P J O K := by unfold markedFee imageFee;positivity

variable [Nonempty J] (h : Board P σ J O x r K) (hK : 1 ≤ K) (hl : Matches P.l P.U P.d)
include h hK hl
omit [DecidableEq O] [DecidableEq E]
theorem full (G : RouteMap V E) (S : Shifts J O) (L : Seating V J ρ)
    (F : V → ℕ → Tag J) (D : Finset E) (z : E → ℂ) (hz : band2 z) :
    Air.Box r ((markedFee P J O K)^D.card)
      (fun t => packed (vary P σ (x+t)) G S L F D z) := by
  have hh := (image h hK hl G S L F D hz).mul
    ((Air.Box.const ((Fintype.card (Fock ρ):ℂ)⁻¹)).mul (scalar h.zero D.card))
  rw [norm_inv,Complex.norm_natCast] at hh
  have hp : (Fintype.card (Fock ρ):ℝ) ≠ 0 := by positivity
  rw [mul_mul_mul_comm, mul_inv_cancel₀ hp,one_mul,← mul_pow] at hh
  exact hh.congr fun t _ => by simp only [packed,normConst,Complex.ofReal_pow,Complex.ofReal_inv,inv_pow]

open Harmonic
variable {n₀ : ℕ}
theorem loose [Nonempty ι] (G : RouteMap V (Bond n₀ × ι)) (S : Shifts J O)
    (L : Seating V J ρ) (F : V → ℕ → Tag J)
    (hu : markedFee P J O K ^ Fintype.card ι ≤ W₀) :
    Fog.Loose r W₀ (fun t => electronic (vary P σ (x+t)) G S L F) :=
  Fog.rolled (H:=fun t => packed (vary P σ (x+t)) G S L F)
    (marked_nn _ _ _ hK) hu (fun _ => extract_laurent _ _ _ _ _) (full h hK hl G S L F)

end Vapor

end Cellar.Wire
end Mol
end Plaquette
