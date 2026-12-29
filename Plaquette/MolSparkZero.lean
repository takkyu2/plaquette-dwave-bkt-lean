module

public import Plaquette.MolSparkCharge
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! For an isolated vertex every nonzero component of the source sum has zero trace. -/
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

variable {B₀ : Tag J → Rep κ} {i j : Tag J} {k : ℤ} {p : ℕ}

theorem Tuning.autonomous (P : Tuning) (J : Type) [Fintype J] [DecidableEq J] :
    Commute (localN (chair J)) (P.trueCell J) :=
  (localN_comm (chair_ok J) ..).smul_right _

theorem Tuning.read_one (P : Tuning) (f : ℕ → Tag J) :
    P.read f (exp (P.trueCell J)) = 1 := by
  rw [read,sourceD,insertD,bouquet,Finset.mul_sum,trace_sum,
    sum_eq_single_of_mem 0 (by simp [strings])]
  · simp [ribbon,stack,show (exp (P.trueCell J)).trace = P.singleZ J from rfl,
      div_self (P.singleZ_pos J).ne']
  intro k _ hk
  rw [Matrix.mul_smul,trace_smul,smul_eq_mul,
    trace_charged (P.autonomous J) (ribbon_charge (chair_ok J) f k) hk,mul_zero]

end Cellar.Wire
end Mol
end Plaquette
