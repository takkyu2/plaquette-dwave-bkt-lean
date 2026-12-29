module

public import Plaquette.Shell
public import Plaquette.Spectral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Dyadic finite range decomposition without inverse bounds on the increment. The two recursions are polynomial, including at the zero mode. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Height
open Tensor


def spanR (j : ℕ) := 2^j

theorem span_pos (j : ℕ) : 0 < spanR j := by unfold spanR; positivity
theorem span_next (j : ℕ) : spanR (j+1) = 2*spanR j := by simp [spanR,pow_succ,mul_comm]

def low (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | j+1 => low x j * (1-(spanR j:ℝ)^2/8 * x * low x j)

def mask (x : ℝ) (j : ℕ) := 1-(spanR j:ℝ)^2/8*x*low x j

theorem low_next (x : ℝ) (j : ℕ) : low x (j+1) = low x j * mask x j := rfl
theorem mask_next (x : ℝ) (j : ℕ) : mask x (j+1) = (2*mask x j-1)^2 := by
  rw [mask,low_next,span_next,mask]
  push_cast
  ring

theorem zoom {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 8) (j : ℕ) :
    low x j ∈ Set.Icc (0:ℝ) 1 ∧ mask x j ∈ Set.Icc (0:ℝ) 1 := by
  induction j with
  | zero =>
    simp [low,mask,spanR]
    constructor <;> linarith [hx.1,hx.2]
  | succ j ih =>
    rcases ih with ⟨⟨hl,hL⟩,hm,hM⟩
    rw [low_next,mask_next]
    exact ⟨⟨mul_nonneg hl hm,(mul_le_of_le_one_right hl hM).trans hL⟩,
      sq_nonneg _,by nlinarith [mul_nonneg hm (sub_nonneg.mpr hM)]⟩

def pass (x : ℝ) (j : ℕ) := low x j ^ 12
def shell (x : ℝ) (j : ℕ) :=
  (spanR j:ℝ)^2/8 * low x j ^ 13 * ∑ i ∈ range 12, mask x j ^ i

theorem unit_pass (j : ℕ) : pass 0 j = 1 := by
  have h : low 0 j = 1 := by
    induction j with
    | zero => rfl
    | succ j ih => simp [low_next,mask,ih]
  rw [pass,h,one_pow]

theorem start_pass (x : ℝ) : pass x 0 = 1 := by simp [pass,low]

theorem splitting (x : ℝ) (j : ℕ) : pass x j - pass x (j+1) = x*shell x j := by
  rw [pass,pass,low_next,mul_pow,← mul_one_sub,← neg_sub _ (1:ℝ),← geom_sum_mul,
    shell,mask]
  ring

variable {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 8)
include hx
theorem pass_unit (j : ℕ) : pass x j ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨a,b⟩ := (zoom hx j).1
  exact ⟨pow_nonneg a _,pow_le_one₀ a b⟩

theorem low_band (j : ℕ) : (spanR j:ℝ)^2*x*low x j ≤ 8 := by
  have h := (zoom hx j).2.1
  unfold mask at h
  linarith

theorem shell_band (j : ℕ) :
    (spanR j:ℝ)^2/8 * (pass x j)^2 ≤ shell x j ∧
    shell x j ≤ 2*(spanR j:ℝ)^2 * low x j ^ 13 := by
  obtain ⟨⟨h,h'⟩,a,b⟩ := zoom hx j
  have hS : 1 ≤ ∑ i ∈ range 12, mask x j ^ i := by
    simpa using single_le_sum (f:=fun i => mask x j ^ i)
      (s:=range 12) (fun i _ => pow_nonneg a i) (mem_range.mpr (show 0 < 12 by decide))
  have hT : (∑ i ∈ range 12, mask x j ^ i) ≤ 12 := by
    simpa using sum_le_sum (s:=range 12) (f:=fun i => mask x j ^ i)
      (g:=fun _ => (1:ℝ)) (fun i _ => pow_le_one₀ a b)
  rw [pass,← pow_mul,shell]
  constructor
  · refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hS)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h h' (by decide)) (by positivity)
  · refine (mul_le_mul_of_nonneg_left hT (by positivity)).trans ?_
    linarith [show 0 ≤ (spanR j:ℝ)^2*low x j ^ 13 by positivity]

theorem shell_pos (j : ℕ) : 0 ≤ shell x j :=
  le_trans (by positivity) (shell_band hx j).1

end Height
end Plaquette
