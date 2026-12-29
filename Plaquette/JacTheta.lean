module

public import Plaquette.JacStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A real positive normalizing constant and the Jacobi transform on an arbitrary finite Cartesian lattice. Both phase parameters are free. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Jacobi
open Tensor

variable {I : Type} [Fintype I]

variable {J : Type} [Fintype J] (e : I ≃ J)

theorem pull_vec (A : Sq J) (v : V J) :
    A.submatrix e e *ᵥ (v ∘ e) = (A *ᵥ v) ∘ e := by
  rw [submatrix_mulVec_equiv,Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id]

theorem pull_dot (x y : V J) : (x ∘ e) ⬝ᵥ (y ∘ e) = x ⬝ᵥ y :=
  Equiv.sum_comp e (fun i => x i * y i)

theorem pull_q (A : Sq J) (v : V J) : q (A.submatrix e e) (v ∘ e) = q A v := by
  rw [q,pull_vec,pull_dot,q]

theorem pull_nice {A : Sq J} (ha : Nice A) : Nice (A.submatrix e e) := by
  refine ⟨ha.1.submatrix _,fun x hx => ?_⟩
  let v := x ∘ e.symm
  have he : v ∘ e = x := by ext; simp [v]
  have h₀ : v ≠ 0 := by
    intro h
    exact hx (he.symm.trans (by rw [h]; rfl))
  rw [← he,pull_q]
  exact ha.2 v h₀

theorem pull_inv {A B : Sq J} (hb : Inverts A B) :
    Inverts (A.submatrix e e) (B.submatrix e e) := by
  intro x
  let v := x ∘ e.symm
  have he : v ∘ e = x := by ext; simp [v]
  rw [← he,pull_vec,pull_vec,hb]

include e in
theorem congruent (h : Statement I) : Statement J := by
  intro A B ha hb
  obtain ⟨c,hc,hs⟩ := h _ _ (pull_nice e ha) (pull_inv e hb)
  refine ⟨c,hc,fun x y => ?_⟩
  have he := hs (x ∘ e) (y ∘ e)
  let d := e.symm.arrowCongr (Equiv.refl ℤ)
  rw [← d.tsum_eq,← d.tsum_eq (dual _ _ _)] at he
  refine Eq.trans ?_ (he.trans ?_)
  · refine tsum_congr fun k => ?_
    unfold wave
    rw [← pull_q e A,← pull_dot e]
    rfl
  congr 1
  refine tsum_congr fun k => ?_
  unfold dual
  rw [← pull_q e B (z k-y),← pull_dot e (z k) x]
  rfl

theorem any_size (I : Type) [Fintype I] : Statement I := by
  refine Fintype.induction_empty_option (P:=fun J [Fintype J] => Statement J)
    (fun X Y _ d h => ?_) base (fun _ _ => raised) I
  let _ := Fintype.ofEquiv Y d.symm
  exact congruent d h

theorem formula {A B : Sq I} (ha : Nice A) (hb : Inverts A B) :
    ∃ c : ℝ, 0 < c ∧ ∀ x y, (∑' k, wave A x y k) = (c:ℂ)*(∑' m, dual B x y m) :=
  any_size I A B ha hb

end Jacobi
end Plaquette
