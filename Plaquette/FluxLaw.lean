module

public import Plaquette.AngleTrace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Comparison at a real twist and at a complex twist with the same
real part, and the two-sided finite difference of the real Hamiltonian. -/
@[expose] public section
noncomputable section
open Matrix Finset NormedSpace
namespace Plaquette
namespace Flux
open Tensor
set_option synthInstance.maxSize 4096

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {K H J : Sq ι}

theorem log_tangent (h : K.IsSymm) (k : H.IsSymm) :
    Real.log (exp K).trace - Real.log (exp H).trace ≤ Gibbs.avg K (K-H) := by
  have he := Gibbs.endpoint h k (le_refl _)
  have hh := Real.log_le_log (exp_trace_pos h) he
  rw [Real.log_mul (Real.exp_pos _).ne' (exp_trace_pos k).ne',Real.log_exp] at hh
  linarith

theorem log_mid (h : K.IsSymm) (k : H.IsSymm) (j : J.IsSymm) :
    2 * Real.log (exp K).trace - Real.log (exp H).trace - Real.log (exp J).trace ≤
      Gibbs.avg K (K+K-(H+J)) := by
  rw [map_sub,map_add,map_add]
  have hk := log_tangent h k
  have hj := log_tangent h j
  rw [map_sub] at hk hj
  linarith

variable {n : ℕ} {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]
  (c : Cell P I E) (n : ℕ) (i : Bool) (t s : ℝ)

theorem real_diff :
    realH c n i t + realH c n i t - (realH c n i (t+s) + realH c n i (t-s)) =
    ∑ e : Bond n, (2 - 2 * Real.cos (s*weight i e)) • axis c i t e := by
  rw [realH,realH,realH,add_add_add_comm,add_add_add_comm (home c n) _ (home c n) _,
    add_sub_add_left_eq_sub,← sum_add_distrib,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun e _ => ?_
  simp only [axis,rotor_pair,sub_smul,two_smul]

theorem shell_diff :
    shell c n i t s - realH c n i t =
    ∑ e : Bond n, (Real.cosh (s*weight i e) - 1) • axis c i t e := by
  rw [shell,realH,add_sub_add_left_eq_sub,← sum_sub_distrib]
  simp only [sub_smul,one_smul]

theorem cos_loss2 (x : ℝ) : |2 - 2 * Real.cos x| ≤ x^2 := by
  rw [abs_of_nonneg (by linarith [Real.cos_le_one x])]
  linarith [Real.one_sub_sq_div_two_le_cos (x := x)]

theorem small {n : ℕ} {s : ℝ} (hs : |s| ≤ 4) (i : Bool) (e : Bond n) :
    |s*weight i e| ≤ 1 := by
  rw [abs_mul,weight]
  split
  · have hp : 4 ≤ (side n : ℝ) := by unfold side; norm_cast; omega
    rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ 1/(2 * side n)),← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
    linarith
  · simp

theorem cosh_small {x : ℝ} (hx : |x| ≤ 1) : |Real.cosh x| ≤ 2 := by
  rw [abs_of_pos (Real.cosh_pos _)]
  nlinarith [cosh_loss hx,sq_abs x,abs_nonneg x]

theorem weight_total (s : ℝ) (i : Bool) (n : ℕ) :
    ∑ e : Bond n, (s*weight i e)^2 ≤ s^2/2 := by
  simp only [mul_pow,← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (weight_sum i n) (sq_nonneg _)).trans_eq (by ring)

end Flux
end Plaquette
