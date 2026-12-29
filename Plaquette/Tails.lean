module

public import Plaquette.Laws
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Local errors estimated with one or two projections, always at
fixed volume. The estimates do not depend on its dimension. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


variable {κ : Type} [Fintype κ] [DecidableEq κ]

namespace Law
variable {μ : Sq κ →ₗ[ℝ] ℝ} (h : Law μ) {P Q A B : Sq κ}
include h

theorem proj_le (hp : Projection P) : μ P ≤ 1 ∧ 0 ≤ μ P :=
  ⟨h.cap (fun x => by rw [one_mul]; exact hp.le x),h.pos hp.nonneg⟩

theorem cap_pair (A B X : Sq κ) :
    |μ (Aᵀ * X * B)| ≤ Real.sqrt (μ (Aᵀ*A)) * ‖X‖ * Real.sqrt (μ (Bᵀ*B)) := by
  rw [Matrix.mul_assoc,mul_assoc]
  apply (h.cauchy _ _).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (Real.sqrt_le_sqrt (h.squeeze X B)).trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)]

theorem tail_pair (hp : Projection P) (hq : Projection Q) (X : Sq κ) :
    |μ (P * X * Q)| ≤ Real.sqrt (μ P) * ‖X‖ * Real.sqrt (μ Q) := by
  have he := h.cap_pair P Q X
  rwa [hp.square,hq.square,hp.symm.eq] at he

theorem tail_left (hp : Projection P) (X : Sq κ) :
    |μ (P * X)| ≤ Real.sqrt (μ P) * ‖X‖ := by
  have he := h.tail_pair hp (show Projection 1 from ⟨transpose_one,mul_one _⟩) X
  rwa [mul_one,h.one,Real.sqrt_one,mul_one] at he

theorem tail_right (hp : Projection P) (X : Sq κ) :
    |μ (X * P)| ≤ Real.sqrt (μ P) * ‖X‖ := by
  rw [← h.tr,transpose_mul,hp.symm.eq,← norm_tr X]
  exact h.tail_left hp _

theorem tail_self (hp : Projection P) {X : Sq κ} (he : P * X * P = X) :
    |μ X| ≤ μ P * ‖X‖ := by
  have ht := h.tail_pair hp hp X
  rwa [he,mul_right_comm,← sq,Real.sq_sqrt (h.proj_le hp).2] at ht

theorem tail_miss (hp : Projection P) {X : Sq κ} (he : P * X * P = 0) :
    |μ X| ≤ 2 * Real.sqrt (μ (1-P)) * ‖X‖ := by
  have hw : X = (1-P)*X + (P*X)*(1-P) := by rw [sub_mul,mul_sub,he,mul_one,one_mul,sub_zero,sub_add_cancel]
  have hh := (abs_add_le _ _).trans (add_le_add (h.tail_left hp.compl X)
    (h.tail_right hp.compl (P*X)))
  rw [← map_add,← hw] at hh
  have hs : ‖P*X‖ ≤ ‖X‖ := (product_le (short hp) le_rfl).trans_eq (one_mul _)
  exact hh.trans (by linarith [mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg (μ (1-P)))])

theorem tail_replace (hp : Projection P) (X : Sq κ) :
    |μ X - μ (P*X*P)| ≤ 2 * Real.sqrt (μ (1-P)) * ‖X‖ := by
  have hw : X-P*X*P = (1-P)*X + (P*X)*(1-P) := by
    rw [sub_mul,mul_sub,mul_one,one_mul]
    abel
  rw [← map_sub,hw,map_add]
  have hs : ‖P*X‖ ≤ ‖X‖ := (product_le (short hp) le_rfl).trans_eq (one_mul _)
  exact ((abs_add_le _ _).trans (add_le_add (h.tail_left hp.compl X)
    (h.tail_right hp.compl (P*X)))).trans (by
      linarith [mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg (μ (1-P)))])

theorem proj_union (hp : Projection P) (hq : Projection Q) (he : Commute P Q) :
    μ (1-P*Q) ≤ μ (1-P) + μ (1-Q) := by
  have hv : Commute (1-P) (1-Q) := (Commute.one_left _).sub_left ((Commute.one_right _).sub_right he)
  have ht := h.square ((1-P)*(1-Q))
  rw [transpose_mul,hq.compl.symm.eq,hp.compl.symm.eq,Matrix.mul_assoc,
    ← Matrix.mul_assoc (1-P),hp.compl.idem,← Matrix.mul_assoc,hv.symm.eq,
    Matrix.mul_assoc,hq.compl.idem] at ht
  simp only [sub_mul,mul_sub,mul_one,one_mul,map_sub] at *
  linarith

end Law

end Lattice
end Plaquette
