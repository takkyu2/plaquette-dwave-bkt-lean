module

public import Plaquette.MolWireVertex
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Locality of all thermal histories and charge insertions. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Plaquette.Cellar
open Plaquette.Cellar.Wire

namespace Cellar
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology
open scoped Matrix.Norms.L2Operator
variable {ι κ α : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable {J : Type} [Fintype J] [DecidableEq J]
open scoped Kronecker

variable {l : Levels} {d U : ℝ}

variable {M : Tag J → Rep κ} {i j : Tag J} {A B : Op Orb} {X Y : Sq κ}

open Beads
variable {r t q γ w a b c u v s δ ε : ℝ} {p n : ℕ} {f : ℕ → Tag J}
  {D : Finset (Tag J)} {Y₁ Y₂ : Double J} {z : Seen (Tag J)}
  {E : Corner (Deck J) κ} {H : Sq κ}

variable {β g : ℝ}

namespace Wire
variable {D F : Rep κ} {z w' : ℂ} {C Z : CM κ}

open Plaquette.Mol.Cellar.Duo
variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
  {s t : Finset V} {v u : V} {M : V → Tag J → Rep κ}

variable (h : Family M)
include h

omit [DecidableEq V] [Fintype J] [DecidableEq J] in
theorem stack_here (hv : v ∈ s) (f : ℕ → Tag J) (n : ℕ) (b : Bool) :
    Here M s (tint κ (stack (fun i => sourceAt (M v) f i b) n)) := by
  induction n with
  | zero => rw [stack,map_one];exact Here.same M s
  | succ n ih =>
    rw [stack,map_mul]
    exact ih.mul (one_here h hv _ (source_even b))

omit [DecidableEq V] [Fintype J] [DecidableEq J] in
theorem insert_here (hv : v ∈ s) (p : ℕ) (l : Levels) (r : ℝ) (f : ℕ → Tag J) :
    Here M s (tint κ (insertD p l r (M v) f)) := by
  simp only [insertD,bouquet,ribbon,map_sum,map_smul]
  exact Here.sum _ fun _ _ => (stack_here h hv f _ _).scale _

omit [DecidableEq V] in
theorem idle_here (hv : v ∈ s) (l : Levels) (U d β t : ℝ) (q : Twins.Mix) (γ : ℝ) :
    Here M s (tint κ (idle (M v) (h.back v) l U d β t q γ)) := by
  rw [idle,map_add,map_smul]
  exact ((core_here h hv ..).scale _).add (full_here h hv l _)

omit [DecidableEq V] in
theorem event_here (hv : v ∈ s) (l : Levels) (r γ : ℝ) (i : Tag J) (A : Note) (on : Bool) :
    Here M s (tint κ (event (board (h.back v) l).full r γ i A on)) := by
  cases on
  · rw [event,ite_eq_right Bool.false_ne_true,map_smul,map_one]
    exact (Here.same _ _).scale _
  exact full_here h hv l _

omit [DecidableEq V] [Fintype J] [DecidableEq J] in
theorem forward_here (hv : v ∈ s) (hu : u ∈ s) (i j : Tag J) :
    Here M s (tint κ (forward (M v i) (M u j))) where
  away x hx k B := by
    have he : x ≠ v := by rintro rfl;contradiction
    have hf : x ≠ u := by rintro rfl;contradiction
    apply Commute.map
    exact Commute.sum_right _ _ _ fun _ _ =>
      shaft_far _ _ (h.cross he k i) (h.cross hf k j) _ _ _ B
  made Y hy := by
    simp only [forward,shaft,map_sum,map_smul,map_mul]
    exact Commute.sum_left _ _ _ fun _ _ => ((hy _ hv _ _).mul_left (hy _ hu _ _)).smul_left _

omit [DecidableEq V] [Fintype J] [DecidableEq J] in
theorem tilted_here (hv : v ∈ s) (hu : u ∈ s) (i j : Tag J) (z : ℂ) :
    Here M s (tilt (M u j) z (hop2 (M v i) (M u j))) := by
  have hn := one_here h hu j num_even
  rw [tilt,charged_eq,twist_eq,← neg_smul]
  exact (((hn.scale z).propagate).mul (hop_here h hv hu i j)).mul ((hn.scale (-z)).propagate)

end Wire

end Cellar
end Mol
end Plaquette
