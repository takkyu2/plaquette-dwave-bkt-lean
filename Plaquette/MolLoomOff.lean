module

public import Plaquette.MolLoomClear
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Distinct electronic bonds always have one mismatched plate, including after independent tilts. -/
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

omit [Fintype κ] [DecidableEq κ] [Fintype J] in
theorem mismatch (he : e.start ≠ e.finish) (hne : e.plates ≠ f.plates) :
    ∃ a ∈ e.plates, a ∉ f.plates := by
  by_contra! hsub
  apply hne
  apply Finset.eq_of_subset_of_card_le (fun i hi => hsub i hi)
  rw [plates,plates,card_pair he]
  exact (card_insert_le ..).trans (by simp)

theorem Ready.missed (he : e.Ready h l U d K L) (hl : Matches l U d)
    {a : Slot V J} (ha : a ∈ e.plates) :
    let Q := realCopy κ (oneP (single M a) l)
    Q * double κ (e.Z M l U d) * Q = 0 := by
  have hv : tint κ (oneP (single M a) l) =
      tilt (e.east M) e.z (oneP (single M a) l) := by
    simp only [plates,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl
    · exact (tilt_far he.apart _ _).symm
    exact (tilt_low _ _ _).symm
  have hk : oneP (single M a) l * rotor (e.west M) (e.east M) l U d * oneP (single M a) l = 0 := by
    simp only [plates,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl
    · exact left_turn he.apart hl
    exact right_turn he.apart hl
  simp only [realCopy,AlgHom.comp_apply]
  rw [← map_mul,← map_mul,hv,Line.Z,Matrix.mul_smul,Matrix.smul_mul,← map_mul,← map_mul,hk,
    map_zero,smul_zero,map_zero]

theorem Ready.off (he : e.Ready h l U d K L) (hf : f.Ready h l U d K L) (hl : Matches l U d)
    (hne : e.plates ≠ f.plates) :
    let P := double κ (e.cut h l)
    P * lie (double κ (e.Z M l U d)) (double κ (f.Y M l)) * P = 0 := by
  obtain ⟨a,ha,hb⟩ := mismatch he.diff hne
  have hv : a.1 ∈ e.ends := by
    simp only [plates,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl
    · exact e.ends_west
    exact e.ends_east
  simp only [plates,mem_insert,mem_singleton,not_or] at hb
  dsimp only
  refine kill ?_ ?_ (he.missed hl ha) ((hf.Y_other hb.1 hb.2 _).map (double κ))
  · change realCopy κ (gates h l e.ends) * realCopy κ (oneP (single M a) l) = _
    rw [← map_mul,unite' h l hv];rfl
  change realCopy κ (oneP (single M a) l) * realCopy κ (gates h l e.ends) = _
  rw [← map_mul,unite h l hv];rfl

end Line

end Wire

end Cellar
end Mol
end Plaquette
