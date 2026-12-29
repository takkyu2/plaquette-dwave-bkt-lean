module

public import Plaquette.BellTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Absolute and weighted tail constants for the signed step, uniform on a full interval of Gaussian widths. -/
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


def mass (q : ℝ) := 400/q^3
def shrink (q : ℝ) (n : ℕ) := exp (-(n:ℝ)*q/9)
def rate (q : ℝ) := 8*q/9

theorem rate_pos (hq : 0 < q) : 0 < rate q := by unfold rate; positivity
theorem mass_pos (hq : 0 < q) : 0 < mass q := by unfold mass; positivity
theorem shrink_pos (q : ℝ) (n : ℕ) : 0 < shrink q n := exp_pos _

theorem fee_bound (hq : 0 < q) (hu : q ≤ 1) :
    Harmonic.fee q ≤ 4/q := by
  have h : q/2 ≤ 1-exp (-q) := by
    rw [exp_neg,le_sub_comm,← one_div,div_le_iff₀ (exp_pos _)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp q) (by linarith))
    nlinarith
  have he := one_div_le_one_div_of_le (show 0 < q/2 by positivity) h
  rw [one_div,one_div] at he
  have hv : 4/q = 2*(q/2)⁻¹ := by ring
  rw [Harmonic.fee,hv]
  linarith

theorem strip_mass (hq : 0 < q) (hu : q ≤ 1) :
    HasSum (fun k : ℤ => 5/q^2 * toll (-(q/9)) k) (5/q^2 * Harmonic.fee (q/9)) ∧
      5/q^2 * Harmonic.fee (q/9) ≤ mass q/2 := by
  have hh : 0 < q/9 := by positivity
  refine ⟨(Harmonic.sum_shell hh).mul_left _,?_⟩
  refine (mul_le_mul_of_nonneg_left (fee_bound hh (by linarith))
    (by positivity : 0 ≤ 5/q^2)).trans ?_
  unfold mass
  field_simp
  norm_num

theorem jump_price (hq : 0 < q) (hu : q ≤ 1) (ht : q ≤ t) (n : ℕ) :
    price (rate q) n (jump t) ≤ mass q/2 := by
  have h := strip_mass hq hu
  refine le_trans (b:=∑ k ∈ band n, 5/q^2 * toll (-(q/9)) k) (sum_le_sum fun k _ => ?_) ?_
  · refine (mul_le_mul_of_nonneg_right (jump_bound hq hu ht k) (toll_pos ..).le).trans_eq ?_
    rw [mul_assoc,toll,toll,← exp_add,rate]
    congr 2;ring
  exact (h.1.summable.sum_le_tsum _ (fun k _ =>
    mul_nonneg (by positivity) (toll_pos ..).le)).trans (h.1.tsum_eq.le.trans h.2)

end Theta
end Plaquette
