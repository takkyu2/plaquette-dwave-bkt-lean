module

public import Plaquette.MolLoomLine
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! First commutator on an arbitrary region. There are precisely two exceptional plates. -/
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

open Beads.Region
variable {A : Finset V} {x y : E → Slot V J} {i j : E}
  {m : ℕ} {K L : ℝ}

namespace Line
variable {h : Family M} {e f : Line V J κ}

def bracket (X Y : CM κ) := X*Y-Y*X

theorem map_bracket (A B : CM κ) :
    double κ (bracket A B) = lie (double κ A) (double κ B) := by
  rw [bracket,lie,map_sub,map_mul,map_mul]

theorem tilt_bracket (F : Rep κ) (z : ℂ) (X Y : Sq κ) :
    bracket (tilt F z X) (tilt F z Y) = tilt F z (lie X Y) := by
  rw [bracket,lie,map_sub,map_mul,map_mul]

omit [DecidableEq κ] in
theorem bracket_scale (X Y : CM κ) (z w : ℂ) :
    bracket (z • X) (w • Y) = (z*w) • bracket X Y := by
  simp only [bracket,Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_sub,mul_comm w z]

theorem Ready.Z_other (he : e.Ready h l U d K L) (hl : Matches l U d)
    {u : Slot V J} (h₁ : u ≠ e.start) (h₂ : u ≠ e.finish) :
    Keeps (single M u) (e.Z M l U d) := by
  intro A
  exact (tilt_other (h h₂) _ (rotor_far he.apart hl (h h₁) (h h₂) A)).smul_right _

theorem Ready.Y_other (_he : e.Ready h l U d K L)
    {u : Slot V J} (h₁ : u ≠ e.start) (h₂ : u ≠ e.finish) :
    Keeps (single M u) (e.Y M l) := by
  intro A
  exact (tilt_other (h h₂) _ (clear_far (h h₁) (h h₂) l A)).smul_right _

theorem Ready.first (he : e.Ready h l U d K L) (hl : Matches l U d) (hs : e.ends ⊆ A) :
    lie (double κ (e.Z M l U d)) (∑ v ∈ A, realCopy κ (core (M v) l U d)) = -double κ (e.O M l) := by
  let H := fun i : Slot V J => oneH (single M i) l U d
  have heq : ∑ v ∈ A, realCopy κ (core (M v) l U d) =
      ∑ i ∈ A ×ˢ (univ : Finset (Tag J)), realCopy κ (H i) := by
    rw [sum_product]; simp only [core,map_sum,H,single,oneH]
  have hp : e.plates ⊆ A ×ˢ (univ : Finset (Tag J)) := by
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact mem_product.mpr ⟨hs e.ends_west,mem_univ _⟩
    obtain rfl := mem_singleton.mp hi
    exact mem_product.mpr ⟨hs e.ends_east,mem_univ _⟩
  have hh : Enabled (fun i => realCopy κ (H i)) e.plates (double κ (e.Z M l U d)) := by
    intro i hi
    simp only [plates,mem_insert,mem_singleton,not_or] at hi
    exact (he.Z_other hl hi.1 hi.2 _).map (double κ)
  rw [heq,lie_last,← sum_subset hp (fun i _ hi => lie_eq_zero (hh i hi).symm),
    plates,sum_pair he.diff,← lie_add,← map_add]
  change lie _ (double κ (tint κ (sum2 (e.west M) (e.east M) l U d))) = _
  rw [← map_bracket,← tilt_pair he.apart e.z]
  rw [Z,bracket,Matrix.smul_mul,Matrix.mul_smul,← smul_sub]
  rw [← bracket]
  rw [tilt_bracket,first_lie he.apart hl,map_neg,smul_neg,map_neg,O]

end Line

end Wire

end Cellar
end Mol
end Plaquette
