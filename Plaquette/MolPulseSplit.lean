module

public import Plaquette.MolPulsePart
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! All active marked bonds stay in the marked heat kernel, with other bonds accounted by events. -/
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

omit [DecidableEq O] in
theorem edge_spread [Nonempty J] (z : E → ℂ) (hd : D ⊆ B) (hk : K ⊆ D)
    (hn : ∀ e ∈ D \ K, ¬ G.ends e ⊆ T) :
    (∑ e ∈ D, pieceAt P G S L z (enabled T) e) +
      neutral (P.linkX O) z (B \ D) (Fock ρ) =
      (∑ e ∈ K, pieceAt P G S L z (enabled T) e) +
      ∑ e ∈ B \ K, burst P G S L z e (decide (e ∈ D)) := by
  have he : B \ K = (D \ K) ∪ (B \ D) := by
    ext e
    simp only [mem_union]
    grind
  have he' : Disjoint (D \ K) (B \ D) :=
    disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 (mem_sdiff.mp hx).1
  rw [he,sum_union he',← sum_sdiff hk,add_comm _ (∑ e ∈ K, pieceAt P G S L z (enabled T) e),add_assoc,neutral]
  congr 1
  exact congrArg₂ (· + ·)
    (sum_congr rfl fun e he => by
      rw [burst_on P G S L z _ (zero_product G (hn e he)),decide_eq_true (mem_sdiff.mp he).1])
    (sum_congr rfl fun e he => by
      rw [decide_eq_false (mem_sdiff.mp he).2,burst_off])

omit [DecidableEq O] [Fintype O] in
theorem indoor_fixed (hi : ∀ e ∈ I, Disjoint (G.ends e) T) (hw : W₀ ⊆ I) :
    ∀ e ∈ (D ∪ W₀) \ indoor G T D, ¬ G.ends e ⊆ T := by
  intro e he ht
  obtain ⟨hu,hn⟩ := mem_sdiff.mp he
  rcases mem_union.mp hu with h|h
  · exact hn (mem_filter.mpr ⟨h,ht⟩)
  have hv : G.src e ∈ G.ends e := by simp [RouteMap.ends]
  exact disjoint_left.mp (hi _ (hw h)) hv (ht hv)

open scoped Matrix.Norms.Operator in
omit [DecidableEq O] in
theorem burst_identity [Nonempty J] [Fintype E] (z : E → ℂ)
    (ht : T ⊆ G.support B) (hi : Picked B G.ends T I) (hd : D ⊆ B \ I) (hw : W₀ ⊆ I) :
    field P G S L (enabled T) z (G.support B) (D ∪ W₀) +
      neutral (P.linkX O) z (B \ (D ∪ W₀)) (Fock ρ) =
      rest P L (G.support B \ T) (field P G S L (enabled T) z T (indoor G T D)) +
      pulses (B \ indoor G T D) (billRate P J S z) (actPair P G S L D) W₀ := by
  have hd' : D ∪ W₀ ⊆ B := union_subset (hd.trans sdiff_subset) (hw.trans hi.1)
  have hk : indoor G T D ⊆ D ∪ W₀ := (filter_subset ..).trans subset_union_left
  rw [field_sum,add_assoc,edge_spread P G S L z hd' hk (indoor_fixed G hi.2.1 hw),
    nodes_split P L ht,rest,field_sum,pulse_eval]
  simp only [flipAt,add_assoc]

end Cellar.Wire
end Mol
end Plaquette
