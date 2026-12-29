module

public import Plaquette.CrownBouquet
public import Mathlib.Data.Finset.NoncommProd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Finite products of operators with disjoint supports. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Cellar
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology
open scoped Matrix.Norms.L2Operator
variable {ι κ α : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable {R S : Type} [Monoid R] [Monoid S] {D E : Finset α} {f g : α → R}

def pack (D : Finset α) (f : α → R) := (D.toList.map f).prod
abbrev Separate (D : Finset α) (f : α → R) :=
  (D : Set α).Pairwise (Function.onFun Commute f)

theorem Separate.mono (h : Separate D f) (hs : E ⊆ D) : Separate E f :=
  fun _ i _ j => h (hs i) (hs j)

theorem Separate.noncomm (h : Separate D f) : pack D f = D.noncommProd f h := by
  classical
  unfold pack
  have ht := noncommProd_toFinset D.toList f
    (show (D.toList.toFinset : Set α).Pairwise _ by rw [toList_toFinset];exact h) D.nodup_toList
  exact ht.symm.trans (noncommProd_congr (toList_toFinset _) (by intros;rfl) _)

@[simp] theorem pack_empty (f : α → R) : pack ∅ f = 1 := by simp [pack]

theorem pack_congr (h : ∀ i ∈ D, f i = g i) : pack D f = pack D g := by
  unfold pack
  exact congrArg List.prod (List.map_congr_left (by simpa using h))

theorem pack_commute {x : R} (h : ∀ i ∈ D, Commute x (f i)) : Commute x (pack D f) := by
  apply Commute.list_prod_right
  intro y hy
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
  exact h i (mem_toList.mp hi)

theorem pack_map {T : Type} [FunLike T R S] [MonoidHomClass T R S] (u : T)
    (D : Finset α) (f : α → R) : u (pack D f) = pack D (fun i => u (f i)) := by
  simp only [pack,map_list_prod,List.map_map,Function.comp_def]

theorem pack_one (D : Finset α) : pack D (fun _ => (1:R)) = 1 := by
  simp [pack]

variable [DecidableEq α] {i : α}

theorem Separate.insert_head (h : Separate (insert i D) f) (hi : i ∉ D) :
    pack (insert i D) f = f i * pack D f := by
  rw [h.noncomm,(h.mono (subset_insert ..)).noncomm,noncommProd_insert_of_notMem _ _ _ _ hi]

theorem Separate.insert_last (h : Separate (insert i D) f) (hi : i ∉ D) :
    pack (insert i D) f = pack D f * f i := by
  rw [h.noncomm,(h.mono (subset_insert ..)).noncomm,noncommProd_insert_of_notMem' _ _ _ _ hi]

theorem Separate.left (h : Separate D f) (hi : i ∈ D) :
    pack D f = f i * pack (D.erase i) f := by
  have hh : Separate (insert i (D.erase i)) f := by rwa [insert_erase hi]
  nth_rw 1 [← insert_erase hi]
  exact hh.insert_head (notMem_erase _ _)

theorem Separate.right (h : Separate D f) (hi : i ∈ D) :
    pack D f = pack (D.erase i) f * f i := by
  have hh : Separate (insert i (D.erase i)) f := by rwa [insert_erase hi]
  nth_rw 1 [← insert_erase hi]
  exact hh.insert_last (notMem_erase _ _)

theorem Separate.union (h : Separate (D ∪ E) f) (hd : Disjoint D E) :
    pack (D∪E) f = pack D f * pack E f := by
  rw [h.noncomm,(h.mono subset_union_left).noncomm,(h.mono subset_union_right).noncomm,
    noncommProd_union_of_disjoint hd]

end Cellar
end Plaquette
