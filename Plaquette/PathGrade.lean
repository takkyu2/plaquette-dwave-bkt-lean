module

public import Plaquette.CoupledBanks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Only histories with zero net transfer through the two faces can contribute to an unmarked trace. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Surface
open Tensor Mirror
open scoped Kronecker


namespace Phase
variable {I : Type} [Fintype I]


variable {C α : Type} [Fintype C] [DecidableEq C]


variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [DecidableEq ι]
variable {a : Slice C κ α} {q : κ → ℝ} {w : C → ℝ}

structure Tracker (a : Slice C κ α) (q : κ → ℝ) (w : C → ℝ) : Prop where
  stay : ∀ u, Shift q (a.stay u) 0
  pass : ∀ u c, Shift q (a.pass u c) (w c)

omit [Fintype C] [DecidableEq C] [Fintype κ] in
theorem Tracker.dilute (h : Tracker a q w) (r : ℝ) : Tracker (a.dilute r) q w where
  stay u := (shift_id q).add ((h.stay u).smul _)
  pass u c := (h.pass u c).smul _

omit [Fintype κ] [DecidableEq κ] in
theorem Tracker.slot (h : Tracker a q w) (u : α) (s : Fock C) :
    Shift q (a.step u s) (charge w s) := by
  rcases lt_trichotomy s.card 1 with h₁|h₁|h₁
  · have he : s = ∅ := card_eq_zero.mp (by omega)
    rw [he,Slice.step_nil,charge,sum_empty]
    exact h.stay u
  · obtain ⟨c,rfl⟩ := card_eq_one.mp h₁
    rw [Slice.step_one,charge,sum_singleton]
    exact h.pass u c
  · rw [a.step_extra u s h₁]; exact fun _ _ he => (he rfl).elim

theorem history_empty (a : Slice C κ α) (o : ι → ℕ) (A : ι → α → Sq κ)
    (l : List α) (u : α) (s : Fock C) (x : Paths C l) :
    a.history o A (u::l) (s,x) ∅ = a.step u s * a.history o A l x ∅ := by
  simp [Slice.history_cons,Slice.addSlot,Slice.marks]

theorem Tracker.history (h : Tracker a q w) (o : ι → ℕ) (A : ι → α → Sq κ)
    (l : List α) (x : Paths C l) :
    Shift q (a.history o A l x ∅) (count w l x) := by
  induction l with
  | nil =>
    simpa [Slice.history,count] using shift_id q
  | cons u l ih =>
    obtain ⟨s,x⟩ := x
    rw [history_empty,count]
    exact (h.slot u s).mul (ih x)

theorem Tracker.balance (h : Tracker a q w) (l : List α) (n : ℕ) :
    Quiet (count w (subdivide n l)) (a.vacuum l n) := by
  intro x hx
  rw [Slice.vacuum,Slice.coefficient,Slice.vector,trace] at hx
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero hx
  exact ((h.dilute (dt n)).history _ _ _ x i i hi).symm.trans (sub_self _)

end Phase

end Surface
end Plaquette
