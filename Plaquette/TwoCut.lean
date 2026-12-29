module

public import Plaquette.SeamBudget
public import Plaquette.SeamCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Contract disjoint collections of crossing pairs and control their adjoints. -/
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


def assemble (F : J → Sq I) (w : J → ℝ) := ∑ i, w i • F i

omit [Fintype I] in
theorem assemble_sub (F : J → Sq I) (w v : J → ℝ) :
    assemble F w - assemble F v = assemble F (w-v) := by
  simp only [assemble,Pi.sub_apply,sub_smul,sum_sub_distrib]

theorem assemble_comm (F : J → Sq I) (hf : ∀ i j, Commute (F i) (F j)) (w v : J → ℝ) :
    Commute (assemble F w) (assemble F v) :=
  Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ =>
    ((hf i j).smul_left _).smul_right _

theorem pair_slide {x y z : Sq I} (hy : anti x y = 0) (hz : anti x z = 0) :
    Commute x (y*z) := by
  have he : x*y = -(y*x) := eq_neg_of_add_eq_zero_left hy
  have hf : x*z = -(z*x) := eq_neg_of_add_eq_zero_left hz
  rw [Commute,SemiconjBy,← mul_assoc,he,neg_mul,mul_assoc y,hf,mul_neg,neg_neg,mul_assoc]

theorem pair_comm (l : List α) (n : ℕ) (f h : Bool → Signal C α) :
    Commute (pairOp l n f) (pairOp l n h) :=
  (pair_slide (remove_same _ _ _) (remove_same _ _ _)).mul_left
    (pair_slide (remove_same _ _ _) (remove_same _ _ _))

variable {l : List α} {f : J → Bool → Signal C α} {d : ℝ} {n : ℕ}

def takePairs (l : List α) (n : ℕ) (f : J → Bool → Signal C α) (w : J → ℝ) :=
  assemble (fun i => pairOp l n (f i)) w

variable [DecidableEq J]

theorem take_fee (h : Signals l f d) (hn : 0 < n) (w : J → ℝ) :
    Fee (takePairs l n f w) (∑ i, w i^2*d^2) := by
  intro x
  rw [cost_transpose]
  exact (h.orthogonal hn).upper w x

theorem disjoint_comm (h : Signals l f d) (hn : 0 < n) {w v : J → ℝ}
    (hw : ∀ i, w i = 0 ∨ v i = 0) :
    Commute (takePairs l n f w) (takePairs l n f v)ᵀ := by
  unfold takePairs assemble
  rw [transpose_sum]
  refine Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => ?_
  rw [transpose_smul]
  by_cases hi : i = j
  · subst j
    rcases hw i with he|he
    · rw [he,zero_smul]; exact Commute.zero_left _
    · rw [he,zero_smul]; exact Commute.zero_right _
  · exact Commute.smul_right (Commute.smul_left
      (sub_eq_zero.mp ((h.orthogonal hn).distinct _ _ hi)) _) _

theorem charges (h : Signals l f d) (hn : 0 < n) {w v : J → ℝ} {u : ℝ}
    (hw : ∀ i, w i = 0 ∨ v i = 0)
    (h₁ : ∑ i, w i^2*d^2 ≤ 0.000011*u^2) (h₂ : ∑ i, v i^2*d^2 ≤ 0.000011*u^2) :
    Charges (takePairs l n f w) (takePairs l n f v) u := by
  refine ⟨(take_fee h hn w).relax h₁,(take_fee h hn v).relax h₂,?_,
    disjoint_comm h hn (fun i => (hw i).symm)⟩
  have he : takePairs l n f w - takePairs l n f v = takePairs l n f (w-v) :=
    assemble_sub _ _ _
  rw [he]
  apply (take_fee h hn _).relax
  have hp (i : J) : (w-v) i ^ 2 * d^2 = w i ^ 2 * d^2 + v i ^ 2 * d^2 := by
    rw [Pi.sub_apply]; rcases hw i with hi|hi <;> rw [hi] <;> ring
  simp only [hp,sum_add_distrib]
  linarith only [h₁,h₂]

end Phase

end Surface
end Plaquette
