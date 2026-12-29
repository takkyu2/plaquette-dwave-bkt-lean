module

public import Plaquette.DiskCont
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Uniform meshes from one Gaussian parameter to another. The entire path lies in the given interval. -/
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


def spacing (v : ℝ) (n : ℕ) : ℝ := v/((n:ℝ)+1)
def size (n : ℕ) := (n+1)*(2*(n+1))
def ratioCut (n : ℕ) (t v : ℝ) := walk (2*(n+1)) t (spacing v n) (n+1)

theorem spacing_mul (n : ℕ) (v : ℝ) : ((n+1:ℕ):ℝ)*spacing v n = v := by
  rw [spacing,Nat.cast_succ]
  field_simp

theorem spacing_abs (n : ℕ) (v : ℝ) : ((n+1:ℕ):ℝ)* |spacing v n| = |v| := by
  simpa only [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (n+1))] using congrArg abs (spacing_mul n v)

theorem grid_end (t v : ℝ) (n : ℕ) : pos t (spacing v n) (n+1) = t+v := by
  rw [pos,spacing_mul]

theorem grid_le (hi : i ≤ n+1) (ht : t ≤ a) (hv : t+v ≤ a) :
    pos t (spacing v n) i ≤ a := by
  unfold pos
  rcases le_total 0 (spacing v n) with h|h
  · have h₁ := mul_le_mul_of_nonneg_right (show (i:ℝ) ≤ ((n+1:ℕ):ℝ) by exact_mod_cast hi) h
    rw [spacing_mul] at h₁
    linarith
  exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h)).trans ht

theorem grid_low (ht : q ≤ t) (hv : q ≤ t+v) (n : ℕ) : along q t (spacing v n) (n+1) := by
  intro i hi
  have h := grid_le hi (neg_le_neg ht) (show -t + (-v) ≤ -q by linarith)
  rw [pos,spacing,neg_div,mul_neg] at h
  rw [pos,spacing]
  linarith

theorem ratio_small (n : ℕ) (t v : ℝ) : Small (size n) (ratioCut n t v) := small_walk ..

theorem ratio_cost (hq : 0 < q) (hu : q ≤ 1) (ht : q ≤ t) (hv : q ≤ t+v) (n : ℕ) :
    1 + price (rate q) (size n) (ratioCut n t v) ≤ exp (|v| * mass q) := by
  have he := walk_cost hq hu (grid_low ht hv n) (2*(n+1))
  rw [ceiling,spacing_abs] at he
  exact he

theorem ratio_margin (ha : Big a) (hq : 0 < q) (hu : q ≤ 1) (ht : q ≤ t)
    (hv : q ≤ t+v) (hw : t ≤ 1/a^2) (hw' : t+v ≤ 1/a^2)
    (hs : s ∈ Set.Icc a (2*a)) (hy : y ∈ Set.Icc (1/2:ℝ) 1)
    (hc : (exp (|v| * mass q) - 1)*mass q ≤ 1/40000) (he : z*v = |v|) (n : ℕ) :
    |v| /20000 ≤ z * Seed.slopeSum s y (band (size n)) (ratioCut n t v) := by
  rw [← spacing_abs n v]
  exact walk_gain ha hq hu (grid_low ht hv n) (fun _ hi => grid_le hi hw hw') hs hy
    (by rw [ceiling,spacing_abs];exact hc)
    (by rw [spacing,abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)+1),← mul_div_assoc,he]) n

end Theta
end Plaquette
