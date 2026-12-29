module

public import Plaquette.Marked
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Deletion of a marked electron from the surface history inserts that electron in the half-box trace. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Surface
open Tensor Mirror
open scoped Kronecker


variable {C α : Type} [Fintype C] [DecidableEq C]

variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [DecidableEq ι]


namespace Slice
variable (a : Slice C κ α) (o : ι → ℕ) (A : ι → α → Sq κ) (f : α → C → ℝ)

omit [DecidableEq κ] in
theorem voice_marks (u : α) {H : Type} [Fintype H] (R : Sq H)
    (X : H → Fock ι → Sq κ) (p : Fock ι) (h : H) :
    applyM R (fun k => marks o A u (X k) p) h =
      marks o A u (fun t => applyM R (fun k => X k t) h) p := by
  unfold marks
  rw [voice_sum]
  exact sum_congr rfl fun _ _ => by rw [voice_scale,voice_mul]

omit [DecidableEq κ] in
theorem voice_slot (l : List α) (u : α) (X : Paths C l → Fock ι → Sq κ)
    (s : Fock C) (h : Paths C l) (p : Fock ι) :
    applyM (remove f l) (fun k => a.addSlot o A u s (stamp l k) (X k) p) h =
      a.addSlot o A u s (-stamp l h)
        (fun t => applyM (remove f l) (fun k => X k t) h) p := by
  unfold addSlot
  rw [voice_add,voice_mul]
  by_cases he : s = ∅
  · simp only [ite_eq_left he,voice_stamp,voice_marks,neg_smul]
  · simp [he,applyM]

theorem delete_first (j : ι) (he : ∀ u, ∑ i, f u i • a.pass u i = A j u)
    (l : List α) (h : Paths C l) (p : Fock ι) (hp : ∀ i ∈ p, o j < o i) :
    applyM (remove f l) (fun k => a.history o A l k p) h =
      a.history o A l h (insert j p) := by
  induction l generalizing p with
  | nil => simp [remove,history,applyM]
  | cons u l ih =>
    obtain ⟨s,h⟩ := h
    rw [voice_cons]
    simp only [history_cons]
    rw [new_pass,voice_slot,he]
    unfold addSlot
    dsimp only
    rw [ih h p hp]
    have hm : marks o A u (fun t => applyM (remove f l) (fun k => a.history o A l k t) h) p =
        marks o A u (fun t => a.history o A l h (insert j t)) p := by
      unfold marks
      refine sum_congr rfl fun i _ => ?_
      dsimp only
      rw [ih _ _ (fun k hk => hp k (mem_of_mem_erase hk))]
    rw [hm,new_mark o A _ _ _ _ hp]
    by_cases hs : s = ∅
    · simp only [ite_eq_left hs,neg_smul,smul_sub]; abel
    · simp [hs]

def vector (l : List α) (p : Fock ι) (h : Paths C l) := (a.history o A l h p).trace

theorem vector_first (j : ι) (he : ∀ u, ∑ i, f u i • a.pass u i = A j u)
    (l : List α) (p : Fock ι) (hp : ∀ i ∈ p, o j < o i) :
    remove f l *ᵥ a.vector o A l p = a.vector o A l (insert j p) := by
  funext h
  have ht := congrArg Matrix.trace (a.delete_first o A f j he l h p hp)
  simpa only [applyM,trace_sum,trace_smul,smul_eq_mul,mulVec,dotProduct,vector] using ht

end Slice

end Surface
end Plaquette
