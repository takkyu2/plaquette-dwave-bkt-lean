module

public import Plaquette.AlderPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Uniform comparison for the determinant after summing all physical windings. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Alder
open scoped Classical
open Harmonic Coarse Coarse.Background Seed.Coat Seed.Circuit Filter Topology Seed.Reed
open Height hiding flat

variable {n j k l d r L N m : ℕ} {o x y : Site n} {s a t z ε δ E : ℝ}
    {u v : Winding} {F H : Errors n} {U : Bool → Bool → Errors n}
    {X₀ Y₀ : Bool → Site n} {w : Bool → Bool → Winding}


variable {α : ℝ}

structure Proximity (t α y b : ℝ) : Prop where
  low : 9/10 ≤ b
  high : b ≤ 11/10
  near : |y-α*b| ≤ 8*α*t

theorem size {y b : ℝ} (h : Proximity t α y b) (ha : 0 < α) (ht : t ≤ 1/100) :
    4/5*α ≤ y ∧ y ≤ 6/5*α := by
  have hh := abs_le.mp h.near
  have h₁ := mul_le_mul_of_nonneg_left h.low ha.le
  have h₂ := mul_le_mul_of_nonneg_left h.high ha.le
  have h₃ := mul_le_mul_of_nonneg_left ht ha.le
  constructor <;> linarith

theorem pair {y z b c : ℝ} (h : Proximity t α y b) (g : Proximity t α z c)
    (ha : 0 < α) (ht : t ≤ 1/100) :
    |y*z-α^2*(b*c)| ≤ 20*α^2*t := by
  have hb : |α*b| ≤ 11/10*α := by
    rw [abs_of_pos (mul_pos ha (lt_of_lt_of_le (by norm_num) h.low)),mul_comm]
    exact mul_le_mul_of_nonneg_right h.high ha.le
  have hz : |z| ≤ 6/5*α := by
    rw [abs_of_pos (lt_of_lt_of_le (by positivity) (size g ha ht).1)]
    exact (size g ha ht).2
  have hu := (abs_nonneg _).trans h.near
  have he : 0 ≤ t := nonneg_of_mul_nonneg_right hu (by positivity)
  rw [show y*z-α^2*(b*c) = (y-α*b)*z+α*b*(z-α*c) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul (α*b)]
  linarith only [mul_le_mul h.near hz (abs_nonneg _) hu,
    mul_le_mul hb g.near (abs_nonneg _) (by positivity),mul_nonneg (sq_nonneg α) he]

theorem error {V W : Bool → Bool → ℝ} (h : ∀ i j, Proximity t α (V i j) (W i j))
    (ha : 0 < α) (ht : t ≤ 1/100) (hd : |det W| ≤ t) : |det V| ≤ 41*α^2*t := by
  have h₁ := abs_le.mp (pair (h false false) (h true true) ha ht)
  have h₂ := abs_le.mp (pair (h false true) (h true false) ha ht)
  have h₃ := abs_le.mp (show |α^2 * det W| ≤ α^2*t by
    rw [abs_mul,abs_of_nonneg (sq_nonneg α)]
    exact mul_le_mul_of_nonneg_left hd (sq_nonneg α))
  unfold det at h₃ ⊢
  rw [abs_le]
  constructor <;> linarith

end Alder
end Plaquette
