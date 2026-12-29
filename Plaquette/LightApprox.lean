module

public import Plaquette.LightKernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Upper and lower barriers for the square-root polynomial on the full interval. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crystal
namespace Light
open Filter Topology Real

theorem ratio_rise (m : ℕ) : MonotoneOn (ratio m (-u m)) (Set.Ico (-1) 1) := by
  have hd (x : ℝ) (hx : x ∈ Set.Ico (-1:ℝ) 1) := ratio_deriv m (-u m) hx.2
  apply monotoneOn_of_deriv_nonneg (convex_Ico _ _)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
  intro x hx
  have hy : x ∈ Set.Ico (-1:ℝ) 1 := interior_subset hx
  rw [(hd x hy).deriv]
  apply div_nonneg _ (by positivity)
  have hb : |x|^m ≤ 1 := pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨hy.1,hy.2.le⟩)
  rw [← abs_pow] at hb
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hb).1 (u_pos m).le]

theorem ratio_fall (m : ℕ) : AntitoneOn (ratio m (u m)) (Set.Ico (-1) 1) := by
  have hd (x : ℝ) (hx : x ∈ Set.Ico (-1:ℝ) 1) := ratio_deriv m (u m) hx.2
  apply antitoneOn_of_deriv_nonpos (convex_Ico _ _)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
  intro x hx
  have hy : x ∈ Set.Ico (-1:ℝ) 1 := interior_subset hx
  rw [(hd x hy).deriv]
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  have hb : |x|^m ≤ 1 := pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨hy.1,hy.2.le⟩)
  rw [← abs_pow] at hb
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hb).2 (u_pos m).le]

theorem root_error (m : ℕ) {x : ℝ} (h : |x| ≤ 1) :
    |root m x - √(1-x)| ≤ u m := by
  obtain ⟨hx,hy⟩ := abs_le.mp h
  rcases hy.eq_or_lt with rfl|hx'
  · simp [abs_of_pos (u_pos _)]
  have hd : x ∈ Set.Ico (-1:ℝ) 1 := ⟨hx,hx'⟩
  have hz : 0 ∈ Set.Ico (-1:ℝ) 1 := by simp
  have hs := Real.sqrt_pos.mpr (sub_pos.mpr hx')
  have ht : √(1-x) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  have hu := u_pos m
  rw [abs_le]
  rcases le_total 0 x with ha|ha
  · have hl := ratio_rise m hz hd ha
    have hr := ratio_fall m hz hd ha
    simp only [ratio,root_zero,sub_zero,Real.sqrt_one,div_one,le_div_iff₀ hs,div_le_iff₀ hs] at hl hr
    constructor <;> linarith only [hl,hr,mul_pos hs hu]
  · have hl := ratio_rise m hd hz ha
    have hr := ratio_fall m hd hz ha
    simp only [ratio,root_zero,sub_zero,Real.sqrt_one,div_one,le_div_iff₀ hs,div_le_iff₀ hs] at hl hr
    constructor <;> linarith only [hl,hr,mul_le_mul_of_nonneg_right ht hu.le]

theorem green_error (m : ℕ) {x : ℝ} (h : |x| ≤ 1) :
    |(1-x)*green m x - √(1-x)| ≤ 2*u m := by
  have he := root_error m h
  rw [root_eq] at he
  have hv : |u m*x^m| ≤ u m := by
    rw [abs_mul,abs_of_pos (u_pos m),abs_pow]
    exact mul_le_of_le_one_right (u_pos _).le (pow_le_one₀ (abs_nonneg _) h)
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp he).1,(abs_le.mp he).2,(abs_le.mp hv).1,(abs_le.mp hv).2]

theorem root_limit {x : ℝ} (h : |x| ≤ 1) :
    Tendsto (fun m => root m x) atTop (𝓝 (√(1-x))) := by
  exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
    (fun i => by rw [Real.dist_eq]; exact root_error i h) u_zero_limit)


end Light
end Crystal
end Plaquette
