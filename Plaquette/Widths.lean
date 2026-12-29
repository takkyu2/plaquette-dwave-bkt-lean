module

public import Plaquette.DiskLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! An explicit volume-independent interval for varying the auxiliary Gaussian around a fixed physical target. -/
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


def target (a : ℝ) := 1/(4*a^2)
def low (a : ℝ) := 9/(40*a^2)
def high (a : ℝ) := 11/(40*a^2)
def change (a : ℝ) := a^(-1998:ℤ)
def interval (a : ℝ) := Set.Icc (-(change a)) (change a)
def root (a x : ℝ) := Real.sqrt (1/(2*(target a-x)))
def coeff (a : ℝ) (n : ℕ) (x : ℝ) := ratioCut n (target a) (-x)

namespace Width
variable (ha : Big a)
include ha

theorem low_pos : 0 < low a := by have := ha.pos;unfold low; positivity
theorem low_small : low a ≤ 1 := by
  have := ha.pos
  rw [low,div_le_one (by positivity)]
  nlinarith [ha.two]
theorem start : low a ≤ target a := by
  have := ha.pos
  rw [low,target,div_le_div_iff₀ (by positivity) (by positivity)];nlinarith
theorem stop : target a ≤ 1/a^2 := by
  have := ha.pos
  rw [target,div_le_div_iff₀ (by positivity) (by positivity)];nlinarith
theorem change_pos : 0 < change a := zpow_pos ha.pos _
theorem order : -change a ≤ change a := neg_le_self (change_pos ha).le

theorem narrow : change a ≤ 1/(40*a^2) := by
  have hx : 40*a^2 * change a ≤ 1 :=
    (((ha.const (f:=40) (by norm_num) (by norm_num)).mul (ha.self.pow 2)).mul
      (ha.power (-1998))).le_one (by decide)
  have := ha.pos
  rw [le_div_iff₀ (by positivity),mul_comm];exact hx

theorem limits (hx : x ∈ interval a) :
    target a + (-x) ∈ Set.Icc (low a) (high a) := by
  have hh : low a = target a - 1/(40*a^2) := by rw [low,target];ring
  have hh' : high a = target a + 1/(40*a^2) := by rw [high,target];ring
  rw [hh,hh']
  constructor <;> linarith only [hx.1,hx.2,narrow ha]

theorem upper : high a ≤ 1/a^2 := by
  have := ha.pos
  rw [high,div_le_div_iff₀ (by positivity) (by positivity)];nlinarith

theorem square (hx : x ∈ interval a) : (root a x)^2 = 1/(2*(target a-x)) := by
  have ht : 0 < target a-x := (low_pos ha).trans_le (limits ha hx).1
  exact Real.sq_sqrt (by positivity)

theorem root_mem (hx : x ∈ interval a) : root a x ∈ Set.Icc a (2*a) := by
  have := ha.pos
  have ht : 0 < target a-x := (low_pos ha).trans_le (limits ha hx).1
  have h₁ := (limits ha hx).1
  have h₂ := (limits ha hx).2
  rw [low,div_le_iff₀ (by positivity)] at h₁
  rw [high,le_div_iff₀ (by positivity)] at h₂
  have hp : 0 ≤ root a x := sqrt_nonneg _
  constructor
  · apply le_of_sq_le_sq _ hp
    rw [square ha hx,le_div_iff₀ (by positivity)]
    linarith only [h₂]
  apply le_of_sq_le_sq _ (by positivity)
  rw [square ha hx,div_le_iff₀ (by positivity)]
  linarith only [h₁]

theorem bill (hx : x ∈ interval a) : 34/100/(root a x)^2 ≤ rate (low a) := by
  rw [square ha hx,one_div,div_inv_eq_mul,rate,low,show 8*(9/(40*a^2))/9 = 8/11*high a by unfold high;ring]
  linarith only [(limits ha hx).2,(low_pos ha).trans_le (limits ha hx).1]

end Width

end Theta
end Plaquette
