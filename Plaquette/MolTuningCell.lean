module

public import Plaquette.MolTuning
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Local trajectory bounds with one normalization per cell, in the physical representation. -/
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

namespace Tuning
variable (P : Tuning)

def path (t : ℝ) (f₀ : ℕ → Tag J) (k : Seen (Tag J)) (X : Sq (Room J)) (a : ℝ) :=
  Track (board (chair_ok J) P.l).full (P.gas J) P.r P.γ (Intra.highFee J P.β)
    t (stash f₀ P.p) k X a

def read (f₀ : ℕ → Tag J) (X : Sq (Room J)) : ℂ :=
  ((X * P.sourceD f₀).trace / P.singleZ J : ℝ)

theorem read_eq (f₀ : ℕ → Tag J) (X : Sq (Room J)) :
    ((X*P.startD f₀).trace:ℂ) / Fintype.card (Room J) = P.read f₀ X := by
  rw [read,startD,Matrix.mul_smul,trace_smul,smul_eq_mul,normalize]
  push_cast
  have hn : (Fintype.card (Room J):ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

omit [DecidableEq V] in
theorem start_here (L : Seating V J ρ) (v : V) (f₀ : ℕ → Tag J) :
    Here (plate L) {v} (plant L v (P.startD f₀)) := by
  rw [startD,map_smul,sourceD,plant_eq,embed_insert]
  exact (insert_here (seated L) (mem_singleton_self _) ..).scale _

omit [DecidableEq V] in
theorem free_here (L : Seating V J ρ) (v : V) :
    Here (plate L) {v} (plant L v (P.freeCell J)) := by
  rw [freeCell,plant_eq,embed_idle]
  exact idle_here (seated L) (mem_singleton_self _) ..

omit [DecidableEq V] in
theorem move_here (L : Seating V J ρ) (v : V) (i : Tag J) (a : Note) (on : Bool) :
    Here (plate L) {v} (plant L v (P.moveCell i a on)) := by
  rw [moveCell,plant_eq,embed_event]
  exact event_here (seated L) (mem_singleton_self _) ..

end Tuning

namespace Regular
variable [Nonempty J] (hP : Regular P J O δ R σ)
include hP
omit [DecidableEq O]

theorem ticket (hf : Fresh f₀ P.p) :
    Ticket (board (chair_ok J) P.l).full (P.gas J) P.r P.γ (Intra.highFee J P.β)
      δ (P.singleZ J) P.p f₀ (P.sourceD f₀) :=
  Intra.issue (chair_ok J) (room_size J) hP.matchL hP.setting hP.many.pos
    hP.positive hP.temp hP.lower hP.upper hP.cutoff hf

theorem idle_path {X : Sq (Room J)} {k : Seen (Tag J)} (hx : P.path t f₀ k X a) (hu : 0 ≤ θ) :
    P.path (t+θ) f₀ k (waitFor (P.freeCell J) θ * X) a :=
  Track.free hx (idle_sym (chair_ok J)) (idle_low (chair_ok J) hP.matchL)
    (idle_pay (chair_ok J) hP.matchL hP.temp (oven_cost J hP.setting)) hu

omit [DecidableEq V] [Nonempty J] in
theorem move_cost (L : Seating V J ρ) (v : V) (i : Tag J) (a : Note) (on : Bool) :
    ‖plant L v (P.moveCell i a on)‖ ≤ 1 := by
  rw [Tuning.moveCell,plant_eq,embed_event]
  apply (tint_short _).trans
  cases on
  · simp only [event,Bool.false_eq_true,ite_false,norm_smul,Real.norm_eq_abs,norm_one,mul_one]
    exact a.sample_abs hP.setting.reference
  exact (Corner.norm ..).trans ((tag_norm ..).trans a.norm)

end Regular

end Cellar.Wire
end Mol
end Plaquette
