module

public import Plaquette.MolTuningCell
public import Plaquette.AirUltra
public import Plaquette.MolRackHolo
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! An isolated physical cell with the same simultaneous rotation used for the linked problem. -/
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

namespace Hydro
variable (hP : Regular P J O δ R σ)

def isolated : RouteMap Unit Empty where
  src := Empty.elim
  dst := Empty.elim
  diff := fun e => nomatch e
  inj := fun ⦃e⦄ => nomatch e
  degree B v := by rw [Subsingleton.elim B ∅];simp [incident]

def noneAt (J : Type) : Shifts J Empty where
  image := Empty.elim
  free := fun _ ⦃e⦄ => nomatch e
  kind := Empty.elim
  cross := fun e => nomatch e
  flip := Equiv.refl _
  swap := fun e => nomatch e

theorem home (J : Type) [Fintype J] [DecidableEq J] :
    Family (fun _ : Unit => chair J) :=
  ⟨fun _ _ h => chair_ok J (fun e => h (Prod.ext (Subsingleton.elim ..) e)),fun _ _ => rfl⟩

variable (P) (J)
def lone (x : ℂ) := background isolated (noneAt J) (home J) P.l P.U P.d P.γ 0 P.g P.β
  (fun _ => x) 0 {()} ∅

theorem closed (x : ℂ) :
    lone J P x = (-P.β) • localH (home J) P.l P.U P.d P.γ P.g () x := by
  rw [lone,background_sum,sum_empty,add_zero,sum_singleton];rfl

def test (x : ℂ) := (exp (lone J P x)).trace

theorem smooth : Differentiable ℂ (test J P) := by
  have h := heat_read (background_holo isolated (noneAt J) (home J) P.l P.U P.d P.γ 0 P.g P.β
    0 {()} ∅) 1
  simp only [mul_one] at h
  exact h.comp (show Differentiable ℂ (fun z : ℂ => fun _ : Unit => z) from
    differentiable_pi.mpr fun _ => differentiable_id)

theorem real : test J P 1 = (P.singleZ J:ℂ) := by
  rw [test,closed,local_one,← map_smul,← tint_exp,tint_trace];rfl

theorem free [Nonempty J] : test J P 0 = ((exp (P.freeCell J)).trace:ℂ) := by
  rw [test,closed,local_zero,← tint_exp,tint_trace];rfl

def flatFee := Fintype.card (Room J) * Real.exp (target J Empty+1)
def width := 1+2*flatFee J
def cap := radius J Empty (width J)

omit [DecidableEq J] in
theorem flat_pos : 0 < flatFee J := by unfold flatFee;positivity
omit [DecidableEq J] in
theorem cap_pos : 0 < cap J := radius_pos _ _ _

end Hydro

end Cellar.Wire
end Mol
end Plaquette
