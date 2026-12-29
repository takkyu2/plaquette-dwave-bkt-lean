module

public import Plaquette.PolarDiff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A uniform upper bound for a full group. At most a quadratic prefactor is paid for all magnetic weights and the ladder. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crown
open Filter Topology
variable {t w v u x y r q n γ : ℝ}

open Matrix NormedSpace Tensor
open scoped Matrix.Norms.L2Operator
variable {κ : Type} [Fintype κ] [DecidableEq κ]
  {A C R S Z P Q X Y : Sq κ} {f : Sq κ →ₗ[ℝ] ℝ}

variable {m : ℕ} {W : ℕ → Sq κ}

def pole (m k : ℕ) : ℝ := k-(m:ℝ)/2

theorem pole_range {k : ℕ} (hk : k ≤ m) : |pole m k| ≤ (m:ℝ)/2 := by
  have hh : (k:ℝ) ≤ m := by exact_mod_cast hk
  unfold pole; rw [abs_le]; constructor <;> linarith

structure Levels (m : ℕ) (W : ℕ → Sq κ) (A R C : Sq κ) : Prop where
  part : ∑ k ∈ range (m+1), W k = 1
  top : W (m+1) = 0
  nonneg : ∀ k, 0 ≤ (W k).trace
  transport : ∀ k, W k * R = R * W (k+1)
  lower : ∀ k, W k * C = W k * R * A + (pole m k*(pole m k+1)) • W k
  upper : ∀ k, W (k+1) * C = W (k+1) * A * R + (pole m k*(pole m k+1)) • W (k+1)
  commute : Commute R C
  count : ∀ k x, (W k).trace * Real.exp (x * pole m k) ≤ Real.exp (m*Real.log (mass x))

theorem Levels.entry (hw : Levels m W A R C) (hm : 1 ≤ m) (h : Saddle t w)
    (k : ℕ) (hk : k ≤ m) :
    (W k * exp (zone m t w C)).trace - (W (k+1)*exp (zone m t w C)).trace ≤
      Real.exp (m * gain t w + (t+1)) := by
  rw [climb_exp hw.commute (hw.transport k) (hw.lower k) (hw.upper k)]
  refine (mul_le_mul_of_nonneg_left (sub_le_self _ (hw.nonneg _)) (Real.exp_pos _).le).trans ?_
  rw [mul_comm]
  exact h.group_price (by exact_mod_cast hm) (pole_range hk) (hw.count _ _)

theorem steps {b : ℝ} (g : ℕ → ℝ) (h : ∀ k ≤ m, g k - g (k+1) ≤ b) (hg : g (m+1) = 0)
    (hb : 0 ≤ b) (k : ℕ) (hk : k ≤ m+1) : g k ≤ ((m:ℝ)+1)*b := by
  have hd (l : ℕ) (i : ℕ) (hi : i+l=m+1) : g i ≤ l * b := by
    induction l generalizing i with
    | zero =>
      rw [Nat.add_zero] at hi
      simp [hi,hg]
    | succ l ih =>
      rw [Nat.cast_succ]
      linarith only [h i (by omega),ih (i+1) (by omega)]
  refine (hd (m+1-k) k (by omega)).trans (mul_le_mul_of_nonneg_right ?_ hb)
  exact_mod_cast Nat.sub_le (m+1) k

theorem Levels.total (hw : Levels m W A R C) (hm : 1 ≤ m) (h : Saddle t w) :
    (exp (zone m t w C)).trace ≤ ((m:ℝ)+1)^2 * Real.exp (m * gain t w + (t+1)) := by
  let F := exp (zone m t w C)
  let g (k) := (W k * F).trace
  have hv : ∑ k ∈ range (m+1), g k = F.trace := by
    simp only [g,← trace_sum,← Finset.sum_mul,hw.part,one_mul]
  refine hv.ge.trans ((sum_le_sum fun i hi => steps g (hw.entry hm h)
    (by simp [g,hw.top]) (Real.exp_pos _).le i (mem_range.mp hi).le).trans_eq ?_)
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one];ring

end Crown
end Plaquette
