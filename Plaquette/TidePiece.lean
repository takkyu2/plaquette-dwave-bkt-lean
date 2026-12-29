module

public import Plaquette.TideCut
public import Plaquette.BinSeparate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Exact factorization across a time boundary for disjoint even packets. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Matrix Tensor Mirror Filter Topology NormedSpace
open scoped Kronecker Matrix.Norms.Operator
namespace Tide
set_option synthInstance.maxSize 4096

variable {I J κ α γ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype κ] [DecidableEq κ]

open Grove
variable {H : α → Sq κ} {l : List α} {F : I → Duo κ α}

variable [Nonempty κ]

omit [Nonempty κ] [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem isolate (e : I ↪ J) {s : Fock J} (h : ∀ i, e i ∉ s) :
    FitsUnder (Grove.rank order) (pairEmb e) (Grove.both s) := by
  constructor
  · rintro ⟨i,b⟩; exact fun ht => h i (mem_product.mp ht).1
  · rintro ⟨i,b⟩; exact sign_other order_injective b (h i)

omit [Nonempty κ] [Fintype J] [Fintype I] [DecidableEq I] in
theorem joint_index (e : I ↪ J) (s : Fock J) (t : Fock I) :
    index (pairEmb e) (Grove.both s) (Grove.both t) = Grove.both (t.map e ∪ s) := by
  rw [index,both_map]
  ext ⟨u,b⟩; simp [Grove.both]

theorem local_read (H : α → Sq κ) (F : J → Duo κ α) (e : I ↪ J) (u : List α) (t : Fock I) :
    jets H (Grove.rank order ∘ pairEmb e) (duo F ∘ pairEmb e) u (Grove.both t) =
      packet H u (F ∘ e) t := by
  have he := congrFun (pull_jets (pairEmb e) (rank_inj (order_injective.comp e.injective))
    (rank_inj order_injective) H (duo F) u) (Grove.both t)
  rw [pull_eq,show Grove.rank order ∘ pairEmb e = Grove.rank (order ∘ e) from rfl,
    both_sign (order_injective.comp e.injective) (order_injective.comp e.injective),one_smul,
    both_map,← packet,packet_map] at he
  exact he.symm

theorem split (H : α → Sq κ) (F : J → Duo κ α) (e : I ↪ J) (u v : List α)
    {s : Fock J} (t : Fock I) (hd : ∀ i, e i ∉ s)
    (hu : ∀ z ∈ u, ∀ j ∈ s, ∀ b, F j b z = 0) (hv : ∀ z ∈ v, ∀ i b, F (e i) b z = 0) :
    packet H (u ++ v) F (t.map e ∪ s) = packet H u (F ∘ e) t * packet H v F s := by
  have he := (isolate e hd).sequence H (duo F) u v
    (fun z hz j hj => hu z hz j.1 (mem_product.mp hj).1 j.2) (by
      intro m hm
      obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hm
      exact series_zero _ _ _ _ (mem_union_left _ (Finset.mem_map.mpr ⟨i,hi,rfl⟩))
        (fun z hz => hv z hz i.1 i.2))
  have ht := congrFun he (Grove.both t)
  rw [select_at,rightEnd_apply,joint_index,local_read] at ht
  exact ht

end Tide
end Surface
end Plaquette
