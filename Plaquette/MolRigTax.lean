module

public import Plaquette.MolRigSpace
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! The exact chemical shift after collecting both endpoints of every internal molecular edge. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Mol
open scoped Plaquette.Seven

namespace Track
open Plaquette.Track Plaquette.Mol.Cellar Plaquette.Mol.Cellar.Wire Beads Harmonic
open Plaquette.Cellar.Wire (RouteMap tint)
open Molecule (Atom viaF endpt M corner)
variable {n r m : ℕ} {a b : Bool} {x y : Site n} {i j : Fin (r+1)}

variable {e f : Bond n} {p t : Leg n r} {u v : Point n r}

variable (hr : 2 ≤ r) {w : Freq (Leg n r)} {z : Current n}

open Matrix Tensor Crown
set_option synthInstance.maxSize 4096
variable (P : Tuning) {g C U d μ : ℝ} {i₀ j₀ : Copy m}

variable {J κ : Type} [Fintype J] [Fintype κ] [DecidableEq κ]
open Intra

omit [Fintype κ] [DecidableEq κ] in
theorem endpoint_sum (X : Tag J → Sq κ) :
    (∑ e : Edge J, (X (left e) + X (right e))) = (population J-1) • ∑ i, X i := by
  have h := twice_sum (fun i j => X i + X j) (fun i j => add_comm ..)
  let Y := ∑ e : Edge J, (X (left e) + X (right e))
  calc
    Y = (1/2:ℝ) • (Y + Y) := by module
    _ = _ := by
      dsimp only [Y]
      rw [eq_sub_iff_add_eq.mpr h]
      simp only [sum_add_distrib,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ,
        population_eq,← smul_sum]
      module

def offsetSum (J : Type) [Fintype J] (l : Levels) (γ : ℝ) :=
  (population J)⁻¹ * ∑ e : Edge J,
    -(offset l (orient (left e).1 (right e).1) + shiftCost J (rates l).J (rates l) γ)

variable [Nonempty J]
theorem total_detune (M : Tag J → Rep κ) (h : Back M) (l : Levels) (U d γ : ℝ) :
    Intra.V M l U d γ = (-bias l γ) • (∑ i, (M i).atSite volts) +
        offsetSum J l γ • (1:Sq κ) := by
  simp only [Intra.V,Intra.extra,tax,Mol.between,h.side]
  rw [sum_add_distrib,← smul_sum,← sum_smul,smul_add,offsetSum,mul_smul]
  rw [endpoint_sum (fun i => (M i).atSite volts),smul_smul,smul_smul]
  congr 2
  have he := slope_eq J (rates l).J (rates l) γ
  have hp : population J ≠ 0 := by linarith [population_min J]
  unfold bias
  field_simp
  linarith

def driftEnergy := 7*chemical P * P.g^2 - P.l.data.E
def localEnergy (J : Type) [Fintype J] :=
  (Fintype.card (Tag J):ℝ) * driftEnergy P + P.g^2*offsetSum J P.l P.γ

def moleculeH := Seven.h P.U P.d P.l.μ P.l.t P.l.α + (-(chemical P)*P.g^2) • numberOp

theorem plate_potential :
    base P.l P.U P.d + P.g^2 • ((-bias P.l P.γ) • volts) =
      moleculeH P + driftEnergy P • (1:Op Orb) := by
  simp only [base,Seven.Prism.energy,volts,driftEnergy,moleculeH,chemical]
  module

theorem true_electron (M : Tag J → Rep κ) (h : Back M) :
    Intra.trueH M P.l P.U P.d P.γ P.g =
      (∑ i, (M i).atSite (moleculeH P)) +
        P.g • Intra.T M + localEnergy P J • (1:Sq κ) := by
  have he := sum_congr (s₁:=univ) (s₂:=univ) rfl fun i _ => congrArg (M i).atSite (plate_potential P)
  simp only [map_add,map_smul,map_one,sum_add_distrib,← Finset.smul_sum,sum_const,card_univ,
    ← Nat.cast_smul_eq_nsmul ℝ] at he
  rw [Intra.trueH,total_detune M h,core,localEnergy]
  rw [eq_sub_iff_add_eq.mpr he]
  module

end Track
end Mol
end Plaquette
