module

public import Plaquette.PathSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Charge and commutation data for a two-face pair of operator sums. -/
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

variable {J : Type} [Fintype J]


variable {r j x : I → ℝ} {s : ℝ} {F : J → Sq I} {w : J → ℝ}

omit [Fintype I] in
theorem bundle {t : J → ℝ} (ht : ∀ i, (t i)^2 = 1) (hr : ∀ i, Shift r (F i) (t i))
    (hj : ∀ i, w i ≠ 0 → Shift j (F i) (s*t i)) :
    Carries r j s (assemble F w) := by
  intro a b ha
  rw [assemble,Matrix.sum_apply] at ha
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero ha
  rw [Matrix.smul_apply,smul_eq_mul] at hi
  rw [hr i a b (right_ne_zero_of_mul hi)]
  exact ⟨ht i,hj i (left_ne_zero_of_mul hi) a b (right_ne_zero_of_mul hi)⟩

omit [Fintype I] in
theorem weighted {t : J → ℝ} (hr : ∀ i, Shift r (F i) (t i)) (w : J → ℝ) :
    signed r (assemble F w) = assemble F (t*w) := by
  ext a b
  simp only [signed,of_apply,assemble,Matrix.sum_apply,Finset.mul_sum,Pi.mul_apply,Matrix.smul_apply,
    smul_eq_mul]
  refine sum_congr rfl fun i _ => ?_
  by_cases he : F i a b = 0
  · simp only [he,mul_zero]
  rw [hr i a b he,mul_assoc]

theorem banks {l : List α} {n : ℕ} {f : J → Bool → Signal C α}
    {R K X : Paths C (subdivide n l) → ℝ} {t v : J → ℝ}
    (hx : Quiet R X) (ht : ∀ i, t i^2 = 1)
    (hr : ∀ i, Shift R (pairOp l n (f i)) (t i))
    (hj : ∀ i, w i ≠ 0 → Shift K (pairOp l n (f i)) (1*t i))
    (hk : ∀ i, v i ≠ 0 → Shift K (pairOp l n (f i)) (0*t i)) :
    Bridge R K X (takePairs l n f w) (takePairs l n f v) := by
  refine ⟨hx,bundle ht hr hj,bundle ht hr hk,?_⟩
  rw [takePairs,takePairs,weighted hr,assemble_sub]
  exact assemble_comm _ (fun i k => pair_comm l n (f i) (f k)) _ _

end Phase

end Surface
end Plaquette
