module

public import Plaquette.JumpTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Truncate and center the elementary shift. Even with finite support it has an exact signed second moment formula. -/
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


def adjust (n : ℕ) (t : ℝ) := ∑ i ∈ band n, jump t i * bell t i
def step (n : ℕ) (t : ℝ) (m : ℤ) := cut n (jump t) m + (-adjust n t)*point m

theorem step_small (n : ℕ) (t : ℝ) : Small n (step n t) :=
  (cut_small (jump_neg t) n).plus ((point_small n).scale _)

theorem cut_price (n : ℕ) (t : ℝ) (f : ℤ → ℝ) :
    price t n (cut n f) = price t n f :=
  sum_congr rfl fun i hi => by rw [cut,ite_eq_left hi]

theorem step_cost (hq : 0 < q) (hu : q ≤ 1) (ht : q ≤ t) (n : ℕ) :
    price (rate q) n (step n t) ≤ mass q := by
  have hh : |adjust n t| ≤ price (rate q) n (jump t) := by
    simpa [adjust] using test_bound (rate_pos hq).le n (jump t) (bell_abs (hq.trans_le ht).le)
  refine (price_add _ _ _ _).trans ?_
  rw [cut_price,price_scale,price_point,mul_one,abs_neg]
  linarith only [hh,jump_price hq hu ht n]

theorem step_slope (n : ℕ) (t s y : ℝ) :
    Seed.slopeSum s y (band n) (step n t) = Seed.slopeSum s y (band n) (jump t) := by
  refine sum_congr rfl fun m hm => ?_
  by_cases he : m = 0
  · simp [he]
  rw [step,cut,ite_eq_left hm,point,ite_eq_right he,mul_zero,add_zero]

theorem step_error (hq : 0 < q) (hu : q ≤ 1) (ht : q ≤ t) (n : ℕ) (k : ℤ) :
    |(k:ℝ)^2 * bell t k - con n (step n t) (bell t) k| ≤ shrink q n * mass q := by
  have hp := hq.trans_le ht
  have h₀ := drop_error hq hu ht (bell_abs hp.le) (center hp) n
  have h₁ := drop_error hq hu ht (g:=fun i => bell t (k-i)) (fun _ => bell_abs hp.le _)
    (derivative hp k) n
  have he : con n (step n t) (bell t) k =
      ∑ i ∈ band n, jump t i * bell t (k-i) - adjust n t * bell t k := by
    simp only [con,step,add_mul,sum_add_distrib,mul_assoc (-adjust n t),← mul_sum]
    rw [show (∑ i ∈ band n, point i * bell t (k-i)) = bell t k from
      congrFun (con_point n (bell t)) k,neg_mul,← sub_eq_add_neg]
    congr 1
    exact sum_congr rfl fun i hi => by rw [cut,ite_eq_left hi]
  rw [he]
  change |total t 0 - adjust n t| ≤ _ at h₀
  have h₂ := mul_le_of_le_one_right (abs_nonneg (total t 0 - adjust n t)) (bell_abs hp.le k)
  rw [← abs_mul] at h₂
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith only [h₀,h₁,h₂]

end Theta
end Plaquette
