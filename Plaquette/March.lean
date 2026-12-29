module

public import Plaquette.JetProbe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! Moving atoms along shortest coordinate legs on the torus. Path length and every intermediate support are controlled together. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Height
open Tensor

variable {n : ℕ}


inductive March (o : Site n) : Site n → ℕ → Prop
  | start : March o o 0
  | plus {x j} (p : March o x j) (i : Bool) : March o (x+step i) (j+1)
  | minus {x j} (p : March o x j) (i : Bool) : March o (x-step i) (j+1)

variable {o x : Site n} {j : ℕ}

theorem March.length (h : March o x j) : R (x-o) ≤ j := by
  induction h with
  | start => simp [R_zero]
  | @plus x j _ i ih =>
    rw [show x+step i-o=x-o+step i by abel]
    exact (R_step ..).1.trans (by omega)
  | @minus x j _ i ih =>
    have he := (R_step (x-step i-o) i).2
    rw [show x-step i-o+step i=x-o by abel] at he
    omega

theorem March.forward (h : March o x j) (i : Bool) (a : ℕ) :
    March o (x+a • step i) (j+a) := by
  induction a with
  | zero => simpa
  | succ a ih =>
    rw [add_smul,one_smul,← add_assoc,← add_assoc]
    exact ih.plus i

theorem March.backward (h : March o x j) (i : Bool) (a : ℕ) :
    March o (x-a • step i) (j+a) := by
  induction a with
  | zero => simpa
  | succ a ih =>
    rw [add_smul,one_smul,← sub_sub,← add_assoc]
    exact ih.minus i

theorem March.axis (h : March o x j) (i : Bool) (a : Coord n) :
    March o (x + if i then (0,a) else (a,0)) (j+rad a) := by
  cases i
  · have he : rad a • step false = ((rad a:Coord n),0) := by simp [step,nsmul_eq_mul]
    rcases short_repr a with hv|hv
    · have hh := h.forward false (rad a)
      rw [he,← hv] at hh
      exact hh
    have hh := h.backward false (rad a)
    rw [he,sub_eq_add_neg,Prod.neg_mk,neg_zero,← hv] at hh
    exact hh
  have he : rad a • step true = (0,(rad a:Coord n)) := by simp [step,nsmul_eq_mul]
  rcases short_repr a with hv|hv
  · have hh := h.forward true (rad a)
    rw [he,← hv] at hh
    exact hh
  have hh := h.backward true (rad a)
  rw [he,sub_eq_add_neg,Prod.neg_mk,neg_zero,← hv] at hh
  exact hh

theorem nearby_walk (x o : Site n) : ∃ j ≤ 2*R (x-o), March o x j := by
  let y := x-o
  have he := ((March.start (o:=o)).axis false y.1).axis true y.2
  simp only [Bool.false_eq_true,ite_true,ite_false,add_assoc,Prod.mk_add_mk,add_zero,zero_add,
    Prod.mk.eta] at he
  have hv : o+y = x := by unfold y; abel
  rw [hv] at he
  exact ⟨_,by change rad y.1+rad y.2 ≤ 2*max (rad y.1) (rad y.2); omega,he⟩

end Height
end Plaquette
