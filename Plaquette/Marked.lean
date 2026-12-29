module

public import Plaquette.MatVoice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Marked amplitudes of a half box. An empty slot accepts at most one extra odd factor on this side. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Surface
open Tensor Mirror
open scoped Kronecker


variable {C α : Type} [Fintype C] [DecidableEq C]

variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [DecidableEq ι]


structure Slice (C κ α : Type) where
  stay : α → Sq κ
  pass : α → C → Sq κ

namespace Slice
variable (a : Slice C κ α)

def step (u : α) (s : Fock C) :=
  (if s = ∅ then a.stay u else 0) + ∑ i, if s = {i} then a.pass u i else 0

omit [Fintype κ] [DecidableEq κ] in
theorem step_nil (u : α) : a.step u ∅ = a.stay u := by simp [step]

omit [Fintype κ] [DecidableEq κ] in
theorem step_one (u : α) (i : C) : a.step u {i} = a.pass u i := by simp [step]

omit [Fintype κ] [DecidableEq κ] in
theorem step_extra (u : α) (s : Fock C) (h : 1 < s.card) : a.step u s = 0 := by
  have he : s ≠ ∅ := by rintro rfl; simp at h
  have hh (i : C) : s ≠ {i} := by rintro rfl; simp at h
  simp [step,he,hh]

variable (o : ι → ℕ) (A : ι → α → Sq κ)

def marks (u : α) (X : Fock ι → Sq κ) (p : Fock ι) :=
  ∑ j ∈ p, signAt o j p • (A j u * X (p.erase j))

def addSlot (u : α) (s : Fock C) (r : ℝ) (X : Fock ι → Sq κ) (p : Fock ι) :=
  a.step u s * X p + if s = ∅ then r • marks o A u X p else 0

def history : (l : List α) → Paths C l → Fock ι → Sq κ
  | [] => fun _ p => if p = ∅ then 1 else 0
  | u::l => fun (x : Fock C × Paths C l) =>
    a.addSlot o A u x.1 (stamp l x.2) (history l x.2)

theorem history_cons (l : List α) (u : α) (s : Fock C) (h : Paths C l) :
    a.history o A (u::l) (s,h) = a.addSlot o A u s (stamp l h) (a.history o A l h) := by
  rw [history]

theorem take_empty (f : C → ℝ) (t : Fock C) :
    takeSlot f ∅ t = ∑ i, if t = {i} then f i else 0 := by
  simp [takeSlot,Matrix.sum_apply,create,signAt]

theorem new_pass (u : α) (f : C → ℝ) (s : Fock C) (r : ℝ) (X : Fock ι → Sq κ) (p : Fock ι) :
    ∑ t : Fock C, takeSlot f s t • a.addSlot o A u t r X p =
    if s = ∅ then (∑ i, f i • a.pass u i) * X p else 0 := by
  by_cases hs : s = ∅
  · subst s
    simp only [take_empty,sum_smul]
    rw [sum_comm]
    simp only [ite_smul,zero_smul,sum_ite_eq',mem_univ,ite_true]
    simp [addSlot,step_one,Finset.sum_mul]
  rw [ite_eq_right hs]
  apply sum_eq_zero
  intro t _
  by_cases hh : 1 < t.card
  · have he : t ≠ ∅ := by rintro rfl; simp at hh
    rw [addSlot,a.step_extra u t hh,ite_eq_right he,zero_mul,add_zero,smul_zero]
  have ht : takeSlot f s t = 0 := by
    rw [takeSlot,Matrix.sum_apply]
    apply sum_eq_zero
    intro i _
    have hi : ¬(i ∉ s ∧ t = insert i s) := by
      rintro ⟨he,rfl⟩
      rw [card_insert_of_notMem he] at hh
      have := card_pos.mpr (nonempty_iff_ne_empty.mpr hs)
      omega
    simp [create,hi]
  rw [ht,zero_smul]

omit [DecidableEq κ] in
theorem new_mark (u : α) (X : Fock ι → Sq κ) (j : ι) (p : Fock ι)
    (hl : ∀ i ∈ p, o j < o i) :
    marks o A u X (insert j p) = A j u * X p -
      marks o A u (fun r => X (insert j r)) p := by
  have hj : j ∉ p := fun hj => (lt_irrefl _) (hl _ hj)
  have he : signAt o j p = 1 := by
    rw [signAt,show (p.filter fun i => o i < o j) = ∅ from filter_eq_empty_iff.mpr
      (fun i hi => (not_lt.mpr (hl i hi).le)),card_empty,pow_zero]
  rw [marks,marks,sum_insert hj,sign_insert o j hj,ite_eq_right (lt_irrefl _),he,
    one_mul,one_smul,erase_insert hj,sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [sign_insert o i hj,ite_eq_left (hl _ hi),neg_one_mul,neg_smul,
    erase_insert_of_ne (show j ≠ i from fun h => hj (h.symm ▸ hi))]

end Slice

end Surface
end Plaquette
