module

public import Plaquette.MolWireArea
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Localization of compressed operators and all isolated plaquette Hamiltonians. -/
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

omit [Fintype J] [DecidableEq J] [DecidableEq V] in
theorem Here.pack_all {α : Type} (D : Finset α) {f : α → CM κ} (h : ∀ i ∈ D, Here M s (f i)) :
    Here M s (pack D f) :=
  ⟨fun v hv i A => pack_commute fun j hj => (h j hj).away v hv i A,
    fun Y hy => (pack_commute fun j hj => ((h j hj).made Y hy).symm).symm⟩

variable (h : Family M)
include h

omit [Fintype J] [DecidableEq J] [DecidableEq V] in
theorem one_here (hv : v ∈ s) (i : Tag J) (ha : Commute parity A) :
    Here M s (tint κ ((M v i).atSite A)) where
  away u hu j B :=
    ((h.cross (show u ≠ v by rintro rfl; contradiction) j i).right ha B).map (tint κ)
  made Y hy := hy _ hv i _

omit [DecidableEq V] in
theorem full_here (hv : v ∈ s) (l : Levels) (X : Double J) :
    Here M s (tint κ ((board (h.back v) l).full.op X)) := by
  change Here M s (tint κ ((board (h.back v) l).table.extend X))
  rw [Units.formula,map_sum]
  apply Here.sum
  intro x _
  rw [map_sum]
  apply Here.sum
  intro y _
  rw [map_smul]
  apply Here.scale
  change Here M s (tint κ ((board (h.back v) l).array (Panel.token x y)))
  rw [Panel.array,pack_map]
  exact Here.pack_all _ fun i _ => one_here h hv i (column_even l _)

omit [DecidableEq V] [DecidableEq J] in
theorem core_here (hv : v ∈ s) (l : Levels) (U d : ℝ) :
    Here M s (tint κ (core (M v) l U d)) := by
  rw [core,map_sum]
  exact Here.sum _ fun i _ => one_here h hv i (base_pass ..)

omit [Fintype J] [DecidableEq J] [DecidableEq V] in
theorem hop_here (hv : v ∈ s) (hu : u ∈ s) (i j : Tag J) :
    Here M s (tint κ (hop2 (M v i) (M u j))) where
  away x hx k B := by
    have he : x ≠ v := by rintro rfl;contradiction
    have hf : x ≠ u := by rintro rfl;contradiction
    exact (beam_far _ _ (h.cross he k i) (h.cross hf k j) B).map _
  made Y hy := keeps_hop (hy _ hv _) (hy _ hu _)

omit [DecidableEq J] [DecidableEq V] in
theorem tax_here (hv : v ∈ s) (hu : u ∈ s) (i j : Tag J) (l : Levels) (U d γ : ℝ) :
    Here M s (tint κ (tax J (M v i) (M u j) l U d γ)) := by
  have he : Commute parity volts :=
    num_even.sub_right ((Commute.one_right _).smul_right _)
  simp only [tax,map_add,map_smul,map_one]
  exact (((one_here h hv i he).add (one_here h hu j he)).scale _).add ((Here.same M s).scale _)

omit [DecidableEq V] [DecidableEq J] in
theorem inside_here (hv : v ∈ s) (l : Levels) (U d γ g : ℝ) :
    Here M s (tint κ (Intra.trueH (M v) l U d γ g)) := by
  simp only [Intra.trueH,map_add,map_smul,Intra.T,Intra.V,map_sum]
  exact ((core_here h hv ..).add (((Here.sum _ fun _ _ =>
    hop_here h hv hv _ _).scale _).scale _)).add
      (((Here.sum _ fun _ _ => tax_here h hv hv _ _ _ _ _ _).scale _).scale _)

end Wire

end Cellar
end Mol
end Plaquette
