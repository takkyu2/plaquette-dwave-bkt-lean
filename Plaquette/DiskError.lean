module

public import Plaquette.DiskWalk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Compare the finite convolution against the target Gaussian in supremum norm, without a volume-dependent choice of width. -/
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


theorem con_difference (hd : 0 ≤ d) (n : ℕ) (f : ℤ → ℝ) (h : ∀ m, |F m - G m| ≤ M) (k : ℤ) :
    |con n f F k - con n f G k| ≤ price d n f * M := by
  simpa only [con,mul_sub,sum_sub_distrib] using
    act_bound hd n f (g:=fun m => F m - G m) h k

theorem trunc_nonneg (hq : 0 < q) (u : ℝ) (n : ℕ) : 0 ≤ trunc q u n :=
  add_nonneg (by positivity) (mul_nonneg (abs_nonneg _) (mul_nonneg (shrink_pos ..).le (mass_pos hq).le))

theorem walk_error (hq : 0 < q) (hu : q ≤ 1) (ht : along q t u i) (n : ℕ) (k : ℤ) :
    |bell t k - con (i*n) (lift (walk n t u i)) (bell (pos t u i)) k| ≤
      i * ceiling q u i * trunc q u n := by
  induction i with
  | zero =>
    have hh : lift 0 = point := by funext; simp [lift]
    simp [pos,walk,hh,con_point]
  | succ i ih =>
    have hx := ht.earlier (Nat.le_succ i)
    have he : pos t u (i+1)-u = pos t u i := by unfold pos;push_cast;ring
    have hs := step_taylor hq hu (ht _ le_rfl) (by rw [he];exact ht _ (Nat.le_succ i)) n
    rw [he] at hs
    have hc := (price_lift _ _ _).trans (walk_cost hq hu hx n)
    have h₀ := con_difference (rate_pos hq).le (i*n) (lift (walk n t u i)) hs k
    have h₁ := (h₀.trans (mul_le_mul_of_nonneg_right hc (trunc_nonneg hq u n)))
    rw [walk,Nat.succ_mul,advance_apply (small_walk ..) (step_small ..)]
    refine le_trans (abs_sub_le _ _ _) (le_trans (add_le_add (ih hx) h₁) ?_)
    rw [← add_mul,← add_one_mul,Nat.cast_succ]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (ceil_mono hq u (Nat.le_succ i)) (by positivity)) (trunc_nonneg hq u n)

end Theta
end Plaquette
