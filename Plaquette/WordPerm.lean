module

public import Plaquette.WordMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Reindex a connected collection by permuting the elementary choices. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seed
open scoped Classical
open Matrix Finset Test Polymer Coarse
open Height hiding flat
variable {n j k : ℕ} {X Y : Label n} {o x y : Site n} {s h b p q r : ℝ}
    {I J : Flow n} {ψ φ : Face n} {m : Site n → ℤ}

variable {α : Type} {A B E : Finset α} {H : Contact α}
    {L : α → Label n} {W : α → Word n} {c u : α → ℂ} {D : Coarse.Background n}
    {d : α → ℝ}
variable {z : ℝ} {e : α → ℕ} {C : Finset (Finset α)} {f : α → ℝ} {t : ℕ}

open Coarse.Choices Coarse.Background
variable {a : ℝ}

variable {π₀ : Picture n} {σ : Equiv.Perm α}


theorem sum_key (s : ℝ) (W : α → Word n) (A : Finset α) :
    key s (∑ i ∈ A, W i) = ∑ i ∈ A, key s (W i) := by
  let f : Word n →+ Tagged n := AddMonoidHom.mk' (key s) (key_add s)
  exact map_sum f W A

theorem edge_total (A : Finset α) (W : α → Word n) :
    Height.cost (∑ i ∈ A, W i).1 = ∑ i ∈ A, ∑ l ∈ A, edge (W i).1 (W l).1 := by
  rw [Height.cost,Prod.fst_sum]
  let f : Flow n →+ ℝ := AddMonoidHom.mk' (fun I => edge I (∑ i ∈ A, (W i).1))
    (fun I J => add_edge I J _)
  change f _ = _
  rw [map_sum]
  refine sum_congr rfl fun i _ => ?_
  exact map_sum (AddMonoidHom.mk' (edge (W i).1) (edge_add _)) (fun l => (W l).1) A

namespace Rename
variable (g : Rename s H L E W c e π₀ σ)
include g

theorem graph_move : Preserves σ (graph (reach 0) L) := by
  intro x y
  change (Coarse.band n _).hit (L (σ x)) (L (σ y)) ↔ _
  rw [g.place,g.place]
  exact π₀.band_preserve _ _ _

theorem sets (A : Finset α) :
    region L (σ.finsetCongr A) = π₀.label (region L A) := by
  ext x; obtain ⟨y,rfl⟩ := π₀.site.surjective x
  simp only [mem_region,pass_some,g.place,Frame.label,pass_mem]

theorem entry (ha : A ⊆ E) :
    block s 0 0 H W c (σ.finsetCongr A) = π₀.send (block s 0 0 H W c A) := by
  rw [block,block,π₀.send_smul,g.pair.term (u:=c) (τ:=π₀.value) (fun _ hi => g.value _ (ha hi))]
  congr 1
  apply letter_map
  · rw [sum_key,sum_key,pass_sum,map_sum]
    exact sum_congr rfl fun _ hi => g.moves _ (ha hi)
  rw [edge_total,edge_total,pass_sum]
  refine sum_congr rfl fun _ hi => ?_
  rw [pass_sum]
  exact sum_congr rfl fun _ hl => g.gram _ (ha hi) _ (ha hl)

end Rename

end Seed
end Plaquette
