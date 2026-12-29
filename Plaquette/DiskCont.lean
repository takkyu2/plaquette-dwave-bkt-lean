module

public import Plaquette.DiskError
public import Plaquette.DiskSlope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Continuity of the finite Euler coefficients as a function of the step, including the compensating zeroth mode. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Theta
open Filter Topology Real
open Coarse.Choices
open scoped Classical

variable {u v w a b c t x y q s h d r p M N : ℝ} {j k l m : ℤ} {i n L : ℕ}

variable {f g F G : ℤ → ℝ} {S : Set ℝ} {A B : ℝ → ℤ → ℝ} {z : ℝ}


theorem jump_cont {T : ℝ → ℝ} (h : ContinuousOn T S) (ht : ∀ x ∈ S, 0 < T x) (k : ℤ) :
    ContinuousOn (fun x => jump (T x) k) S := by
  by_cases he : k = 0
  · simp [he,jump_zero,continuousOn_const]
  have hr := h.mul (continuousOn_const (c:=(k:ℝ)))
  unfold jump raw
  refine continuousOn_const.mul ((Real.continuous_cosh.comp_continuousOn hr).div (continuousOn_const.mul ((Real.continuous_sinh.comp_continuousOn hr).pow 2)) ?_)
  exact fun x hx => mul_ne_zero (by norm_num)
    (pow_ne_zero _ (sinh_ne_zero.mpr (mul_ne_zero (ht x hx).ne' (by exact_mod_cast he))))

theorem step_cont {T : ℝ → ℝ} (h : ContinuousOn T S) (ht : ∀ x ∈ S, 0 < T x) (n : ℕ) (k : ℤ) :
    ContinuousOn (fun x => step n (T x) k) S := by
  have hc : ContinuousOn (fun x => adjust n (T x)) S := by
    unfold adjust bell
    exact continuousOn_finsetSum _ fun i _ =>
      (jump_cont h ht i).mul (Real.continuous_exp.comp_continuousOn (h.neg.mul continuousOn_const))
  unfold step
  refine ContinuousOn.add ?_ (hc.neg.mul continuousOn_const)
  by_cases hk : k ∈ band n
  · simp only [cut,hk,ite_true]
    exact jump_cont h ht k
  simp only [cut,hk,ite_false]
  exact continuousOn_const

theorem walk_cont (t : ℝ) (n : ℕ) {U : ℝ → ℝ} (hu : ContinuousOn U S)
    (ht : ∀ x ∈ S, ∀ j ≤ i, 0 < pos t (U x) j) (k : ℤ) :
    ContinuousOn (fun x => walk n t (U x) i k) S := by
  induction i generalizing k with
  | zero => exact continuousOn_const
  | succ i ih =>
    have h₁ := ih (fun x hx j hj => ht x hx j (hj.trans (Nat.le_succ i)))
    have h₂ := step_cont (T:=fun x => pos t (U x) (i+1))
      (continuousOn_const.add (continuousOn_const.mul hu)) (fun x hx => ht x hx _ le_rfl) n
    simp only [walk,advance,touch,con]
    exact (h₁ k).add (hu.mul ((h₂ k).add (continuousOn_finsetSum _ fun l _ =>
      (h₁ l).mul (h₂ (k-l)))))

end Theta
end Plaquette
