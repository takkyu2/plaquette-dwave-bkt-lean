module

public import Plaquette.MolLineBase
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Replace one local insertion at a time inside a current coefficient. -/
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
variable [Fintype E] {j : Freq E} {k : ℤ}

variable {H Z : V → Sq κ}
def fixedAt (M : V → Tag J → Rep κ) (H : V → Sq κ) :=
  ∀ v, Here M {v} (tint κ (H v))
omit [DecidableEq V] [Fintype J] [DecidableEq J] in
theorem fixedAt.sep (hh : fixedAt M H) (A : Finset V) : Separate A H :=
  fun v _ u _ h => tint_comm ((hh v).pass (hh u).away (by simp [h]))

omit [DecidableEq V] [DecidableEq J] in
theorem fixedAt.other (hh : fixedAt M H) (hv : v ≠ u) : Commute (localN (M v)) (H u) :=
  numbers_away (hh u).away (mt mem_singleton.mp hv)

omit [DecidableEq J] in
theorem fix_all (d : Sq κ →ₗ[ℝ] ℝ) (hh : fixedAt M H) (hz : fixedAt M Z)
    (he : ∀ v ∈ A, ∀ Y, Commute (localN (M v)) Y → d (H v * Y) = d (Z v * Y)) :
    d (pack A H) = d (pack A Z) := by
  suffices ∀ Y, (∀ v ∈ A, Commute (localN (M v)) Y) →
      d (pack A H * Y) = d (pack A Z * Y) by
    simpa using this 1 fun _ _ => Commute.one_right _
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
    intro Y hy
    have h := he a (mem_insert_self ..) (pack A H * Y)
      ((pack_commute fun i hi => hh.other (show a ≠ i from
        fun e => ha (e ▸ hi))).mul_right (hy _ (mem_insert_self ..)))
    rw [(hh.sep _).insert_head ha,Matrix.mul_assoc,h,← Matrix.mul_assoc,
      (hz.sep _).insert_last ha,Matrix.mul_assoc (pack A Z)]
    have ht := (pack_commute (D:=A) (x:=Z a) (f:=H) fun i hi =>
      tint_comm ((hz a).pass (hh i).away (by
        simp [show a ≠ i from fun e => ha (e ▸ hi)]))).eq
    rw [ht,Matrix.mul_assoc]
    exact ih (fun v hv => he v (mem_insert_of_mem hv)) _ fun v hv =>
      (hz.other (show v ≠ a from fun e => ha (e ▸ hv))).mul_right (hy v (mem_insert_of_mem hv))
end Cellar.Wire
end Mol
end Plaquette
