module

public import Plaquette.FoldWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! Exact elapsed times between two labelled thermal blocks, including the unused piece at the origin. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Surface
set_option synthInstance.maxSize 4096


variable {N : ℕ}


def duration (β : ℝ) (l : List (Clock N)) := (l.map (width β)).sum

theorem duration_join (β : ℝ) (l r : List (Clock N)) :
    duration β (l ++ r) = duration β l + duration β r := by simp [duration]

theorem duration_mark (β : ℝ) (i : Fin N) (l : List (Clock N)) :
    duration β (some i :: l) = 80 + duration β l := by simp [duration,width]

theorem duration_nonneg {β : ℝ} (hb : 80*N ≤ β) (l : List (Clock N)) :
    0 ≤ duration β l := by
  induction l with
  | nil => exact le_rfl
  | cons u l ih => exact add_nonneg (width_pos hb u) ih

theorem at_i (i : Fin N) : i.val+1 < (reel N).length := by simp [reel]

theorem mark_at (i : Fin N) : (reel N)[i.val+1]'(at_i i) = some i := by simp [reel]

theorem around_one (i : Fin N) :
    ∃ u v, reel N = u ++ some i :: v := by
  refine ⟨(reel N).take (i.val+1),(reel N).drop (i.val+1+1),?_⟩
  conv_lhs => rw [← List.take_append_drop (i.val+1) (reel N)]
  rw [List.drop_eq_getElem_cons (at_i i),mark_at]

theorem around_two (i j : Fin N) (h : i < j) (β : ℝ) :
    ∃ u v y, reel N = u ++ some i :: (v ++ some j :: y) ∧
      duration β v = 80*(j.val-i.val-1:ℝ) := by
  let l := (reel N).drop (i.val+1+1)
  let k := j.val - i.val - 1
  have hl : k < l.length := by
    simp only [l,k,List.length_drop,reel,List.length_cons,List.length_ofFn]
    omega
  have he : l[k] = some j := by
    unfold l; rw [List.getElem_drop]
    have he : i.val+1+1+k = j.val+1 := by unfold k; omega
    simp only [he,mark_at]
  refine ⟨(reel N).take (i.val+1),l.take k,l.drop (k+1),?_,?_⟩
  · have ht := List.take_append_drop k l
    rw [List.drop_eq_getElem_cons hl,he] at ht
    rw [ht]
    conv_lhs => rw [← List.take_append_drop (i.val+1) (reel N)]
    rw [List.drop_eq_getElem_cons (at_i i),mark_at]
  · have hz (v) (hv : v ∈ l.take k) : width β v = 80 := by
      have hm := List.mem_of_mem_take hv
      have hm' : v ∈ List.ofFn (some : Fin N → Clock N) := by
        change v ∈ (none :: List.ofFn some).drop (i.val+1+1) at hm
        rw [List.drop_succ_cons] at hm
        exact List.mem_of_mem_drop hm
      obtain ⟨w,rfl⟩ := List.mem_ofFn.mp hm'
      rfl
    have hmap : (l.take k).map (width β) = (l.take k).map (fun _ => (80:ℝ)) :=
      List.map_congr_left hz
    have hk : (k:ℝ) = (j.val:ℝ)-i.val-1 := by
      unfold k; rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one]
    rw [duration,hmap,List.map_const',List.sum_replicate,List.length_take_of_le hl.le,nsmul_eq_mul,
      hk,mul_comm]


end Surface
end Plaquette
