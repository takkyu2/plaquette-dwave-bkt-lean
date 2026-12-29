module

public import Plaquette.Marked
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! The parity of a word counts both transmitted particles and external odd factors. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Surface
open Tensor Mirror
open scoped Kronecker


variable {C α : Type} [Fintype C] [DecidableEq C]

variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [DecidableEq ι]


def Grade (P X : Sq κ) (r : ℝ) := P * X = r • (X * P)

namespace Grade
variable {P X Y : Sq κ} {r s : ℝ}

omit [DecidableEq κ] in
theorem mul (h : Grade P X r) (k : Grade P Y s) : Grade P (X*Y) (r*s) := by
  unfold Grade at *
  rw [← Matrix.mul_assoc,h,Matrix.smul_mul,Matrix.mul_assoc,k,Matrix.mul_smul,smul_smul,Matrix.mul_assoc]

omit [DecidableEq κ] in
theorem add (h : Grade P X r) (k : Grade P Y r) : Grade P (X+Y) r := by
  unfold Grade at *
  rw [mul_add,add_mul,smul_add,h,k]

omit [DecidableEq κ] in
theorem scale (h : Grade P X r) (c : ℝ) : Grade P (c • X) r := by
  unfold Grade at *
  rw [Matrix.mul_smul,Matrix.smul_mul,h,smul_comm]

omit [DecidableEq κ] in
theorem zero (P : Sq κ) (r : ℝ) : Grade P 0 r := by simp [Grade]

omit [DecidableEq κ] [DecidableEq ι] in
theorem sum {u : Finset ι} {F : ι → Sq κ} (h : ∀ i ∈ u, Grade P (F i) r) :
    Grade P (∑ i ∈ u, F i) r := by
  unfold Grade at *
  rw [Finset.mul_sum,Finset.sum_mul,Finset.smul_sum]
  exact sum_congr rfl h

end Grade

structure Graded (a : Slice C κ α) (P : Sq κ) : Prop where
  square : P*P = 1
  stay : ∀ u, Grade P (a.stay u) 1
  pass : ∀ u j, Grade P (a.pass u j) (-1)

namespace Graded
variable {a : Slice C κ α} {P : Sq κ} (h : Graded a P)
include h

theorem step (u : α) (s : Fock C) : Grade P (a.step u s) ((-1)^s.card) := by
  by_cases he : s = ∅
  · subst s; rw [Slice.step_nil,card_empty,pow_zero]; exact h.stay u
  have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr he)
  by_cases ht : s.card = 1
  · obtain ⟨j,rfl⟩ := card_eq_one.mp ht
    rw [Slice.step_one,card_singleton,pow_one]
    exact h.pass u j
  rw [Slice.step_extra _ _ _ (by omega)]
  exact Grade.zero _ _

theorem hist (o : ι → ℕ) (A : ι → α → Sq κ) (ha : ∀ i u, Grade P (A i u) (-1))
    (l : List α) (z : Paths C l) (s : Fock ι) :
    Grade P (a.history o A l z s) (stamp l z * (-1)^s.card) := by
  induction l generalizing s with
  | nil =>
    simp only [Slice.history,stamp]
    split
    · next he => subst s; simp [Grade]
    · exact Grade.zero _ _
  | cons u l ih =>
    obtain ⟨c,z⟩ := z
    simp only [Slice.history_cons,Slice.addSlot,stamp]
    apply Grade.add
    · rw [mul_assoc]
      exact (h.step _ _).mul (ih z s)
    split
    · next he =>
      subst c; rw [card_empty,pow_zero,one_mul]
      apply Grade.scale
      apply Grade.sum
      intro j hj
      apply Grade.scale
      have he := (ha j u).mul (ih z (s.erase j))
      rwa [mul_left_comm,← pow_succ',card_erase_add_one hj] at he
    · exact Grade.zero _ _

end Graded

end Surface
end Plaquette
