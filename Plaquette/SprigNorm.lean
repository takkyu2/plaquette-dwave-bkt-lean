module

public import Plaquette.SprigProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Quarter and half powers give a uniform summable envelope for differences of products. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test
open Height hiding flat
namespace Sprig
open Loam Scale

variable {n j k d i m : ℕ} {X Y : Label n} {o x y : Site n} {F G : Batch n}
    {s h b r ρ T U l₀ u₀ E V W C M B A C₀ t ε : ℝ} {v : State n}
    {q : ℝ → ℝ} {D H : Background n} {J : ℕ → ℕ} {p : ℕ → State n}
    {x₀ : ℝ} {P₀ : ℝ → Batch n}


open Filter Topology

def small (i : ℕ) (z : ℂ) := ∃ a : ℂ, ‖a‖ ≤ (1/2:ℝ)^i ∧ z = Complex.exp a

variable {a b c e : ℂ} {δ : ℝ}

theorem shell (ha : small i a) : ‖a‖ ≤ Real.exp ((1/2:ℝ)^i) ∧
    ‖a-1‖ ≤ 2*(1/2:ℝ)^i := by
  obtain ⟨x,hx,rfl⟩ := ha
  rw [Complex.norm_exp]
  have h : (1/2:ℝ)^i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  exact ⟨Real.exp_le_exp.mpr ((le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hx)),
    (Complex.norm_exp_sub_one_le (hx.trans h)).trans (by linarith)⟩

theorem times_two (ha : small i a) (hb : small i b) :
    ‖a*b‖ ≤ Real.exp (2*(1/2:ℝ)^i) := by
  rw [norm_mul,two_mul,Real.exp_add]
  exact mul_le_mul (shell ha).1 (shell hb).1 (norm_nonneg _) (by positivity)

theorem near_times (ha : ‖a-1‖ ≤ δ) (hb : ‖b-1‖ ≤ δ) (hd : δ ≤ 2) :
    ‖a*b-1‖ ≤ 4*δ := by
  have ht := norm_sub_norm_le a 1
  rw [norm_one] at ht
  have hv : ‖a‖ ≤ 3 := by linarith
  rw [show a*b-1 = a*(b-1)+(a-1) by ring]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul]
  linarith only [ha,mul_le_mul hv hb (norm_nonneg _) (by norm_num)]

theorem all_small (ha : small i a) (hb : small i b) (hc : small i c) (he : small i e) :
    ‖a*b-c*e‖ ≤ 16*(1/2:ℝ)^i := by
  have h : 2*(1/2:ℝ)^i ≤ 2 := by
    exact mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
  rw [← sub_sub_sub_cancel_right (a*b) (c*e) 1]
  exact (norm_sub_le ..).trans (by linarith only [near_times (shell ha).2 (shell hb).2 h,near_times (shell hc).2 (shell he).2 h])

theorem finite_cut (he : 0 < ε) :
    ∃ K : ℕ, ∀ i ≥ K, 16*(1/2:ℝ)^i ≤ ε*(3/4:ℝ)^i := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num)).const_mul 16
  rw [mul_zero] at ht
  obtain ⟨K,hK⟩ := eventually_atTop.1 (ht.eventually (ge_mem_nhds he))
  refine ⟨K,fun i hi => ?_⟩
  have hm := mul_le_mul_of_nonneg_right (hK i hi) (by positivity : 0 ≤ (3/4:ℝ)^i)
  rwa [mul_assoc,← mul_pow,show (2/3:ℝ)*(3/4) = 1/2 by norm_num] at hm

theorem quotient (ha : ‖a-1‖ ≤ 2*E) (hb : ‖b-1‖ ≤ 2*E) (ht : E ≤ 1/100) :
    ‖a/b-1‖ ≤ 5*E := by
  have ht₁ := norm_sub_norm_le (1:ℂ) b
  rw [norm_sub_rev,norm_one] at ht₁
  have h : 4/5 ≤ ‖b‖ := by linarith
  have h' : 0 < ‖b‖ := by linarith
  rw [div_sub_one (norm_pos_iff.mp h'),norm_div,div_le_iff₀ h',
    ← sub_sub_sub_cancel_right a b 1]
  have he : 0 ≤ E := by linarith [norm_nonneg (a-1)]
  exact (norm_sub_le ..).trans (by linarith [mul_le_mul_of_nonneg_left h he])

end Sprig
end Coarse
end Plaquette
