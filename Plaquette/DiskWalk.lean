module

public import Plaquette.DiskProd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Euler products with both signs of the time step. Keep a uniform weighted mass bound from the first factor to the last. -/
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


def pos (t u : ℝ) (i : ℕ) := t + (i:ℝ)*u
def along (q t u : ℝ) (i : ℕ) := ∀ j ≤ i, q ≤ pos t u j

theorem along.earlier (a : along q t u i) (h : n ≤ i) : along q t u n :=
  fun _ hj => a _ (hj.trans h)

def walk (n : ℕ) (t u : ℝ) : ℕ → ℤ → ℝ
  | 0 => 0
  | i+1 => advance (i*n) (walk n t u i) u (step n (pos t u (i+1)))

theorem small_walk (n : ℕ) (t u : ℝ) (i : ℕ) : Small (i*n) (walk n t u i) := by
  induction i with
  | zero => exact ⟨fun _ _ => rfl,fun _ => rfl⟩
  | succ i ih =>
    rw [walk,Nat.succ_mul]
    exact ih.advance (step_small ..) _

def ceiling (q u : ℝ) (i : ℕ) := exp (i* |u| * mass q)

theorem ceil_pos (q u : ℝ) (i : ℕ) : 0 < ceiling q u i := exp_pos _

theorem ceil_mono (hq : 0 < q) (u : ℝ) (h : n ≤ i) :
    ceiling q u n ≤ ceiling q u i :=
  exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (abs_nonneg _)) (mass_pos hq).le)

theorem walk_cost (hq : 0 < q) (hu : q ≤ 1) (ht : along q t u i) (n : ℕ) :
    1 + price (rate q) (i*n) (walk n t u i) ≤ ceiling q u i := by
  induction i with
  | zero => simp [walk,price_zero,ceiling]
  | succ i ih =>
    have h₀ := ih (ht.earlier (Nat.le_succ i))
    have h₁ := step_cost hq hu (ht _ le_rfl) n
    rw [walk,Nat.succ_mul]
    have hp := price_nonneg (rate q) (i*n) (walk n t u i)
    refine (add_le_add le_rfl (price_advance (rate_pos hq).le (small_walk ..) u
      (step_small n (pos t u (i+1))))).trans ?_
    have hc := mul_le_mul h₀ (add_one_le_exp (|u| * mass q))
      (by have := mass_pos hq; positivity) (ceil_pos ..).le
    rw [ceiling,← exp_add,show i* |u| * mass q + |u| * mass q =
      ((i+1:ℕ):ℝ)* |u| * mass q by push_cast; ring] at hc
    exact le_trans (by linarith only [mul_le_mul_of_nonneg_left h₁ (mul_nonneg (abs_nonneg u)
      (show 0 ≤ 1 + price (rate q) (i*n) (walk n t u i) by linarith))]) hc

end Theta
end Plaquette
