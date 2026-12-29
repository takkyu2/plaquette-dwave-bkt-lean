module

public import Plaquette.JumpCap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A single uniform tail estimate works at all output currents and also controls the zeroth coefficient. -/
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


theorem bell_nonneg (t : ℝ) (k : ℤ) : 0 ≤ bell t k := (exp_pos _).le

theorem bell_le_one (ht : 0 ≤ t) (k : ℤ) : bell t k ≤ 1 :=
  exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (sq_nonneg _))

theorem bell_abs (ht : 0 ≤ t) (k : ℤ) : |bell t k| ≤ 1 := by
  rw [abs_of_nonneg (bell_nonneg ..)]
  exact bell_le_one ht k

theorem strip_tail (hq : 0 < q) (hu : q ≤ 1) (ht : q ≤ t) (hm : m ∉ band n) :
    |jump t m| ≤ shrink q n * (5/q^2 * toll (-(q/9)) m) := by
  have hi : (n:ℝ) ≤ |(m:ℝ)| := by
    exact_mod_cast (not_le.mp (mt mem_band.mpr hm)).le
  refine (jump_bound hq hu ht m).trans ?_
  rw [mul_left_comm (shrink q n),shrink,toll,← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (by linarith only [mul_le_mul_of_nonneg_right hi hq.le,
      mul_nonneg (abs_nonneg (m:ℝ)) hq.le])) (by positivity)

theorem drop_error (hq : 0 < q) (hu : q ≤ 1) (ht : q ≤ t)
    (hg : ∀ m, |g m| ≤ 1) (hs : HasSum (fun m => jump t m * g m) x) (n : ℕ) :
    |x - ∑ m ∈ band n, jump t m * g m| ≤ shrink q n * (mass q / 2) := by
  let f := cut n (fun m => jump t m * g m)
  have hf : HasSum f (∑ m ∈ band n, jump t m * g m) := by
    have h : HasSum f (∑ m ∈ band n, f m) :=
      hasSum_sum_of_ne_finset_zero (fun _ hk => ite_eq_right hk)
    exact (sum_congr rfl (fun _ hk => ite_eq_left hk) : ∑ m ∈ band n, f m =
      ∑ m ∈ band n, jump t m*g m) ▸ h
  have ht' := hs.sub hf
  apply le_trans _ (mul_le_mul_of_nonneg_left (strip_mass hq hu).2 (shrink_pos q n).le)
  have hp (m : ℤ) :
      |jump t m * g m - f m| ≤ shrink q n * (5/q^2 * toll (-(q/9)) m) := by
    by_cases he : m ∈ band n
    · rw [show f m = jump t m*g m from ite_eq_left he,sub_self,abs_zero]
      exact mul_nonneg (shrink_pos ..).le (mul_nonneg (by positivity) (toll_pos ..).le)
    rw [show f m = 0 from ite_eq_right he,sub_zero,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hg m)).trans (strip_tail hq hu ht he)
  have h₁ := (strip_mass hq hu).1.mul_left (shrink q n)
  exact abs_le.mpr ⟨neg_le.mp (hasSum_le (fun m => (neg_le_abs _).trans (hp m)) ht'.neg h₁),
    hasSum_le (fun m => (le_abs_self _).trans (hp m)) ht' h₁⟩

end Theta
end Plaquette
