module

public import Plaquette.NearFlow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The contribution of all the constants and both terminal remainders in (B41). The correction need not be real. -/
@[expose] public section
noncomputable section
open Set Filter Topology
namespace Plaquette
namespace Scale


theorem scaled_log {C E V : ℝ} {N : ℕ} {v e : ℕ → ℝ} {a : ℕ → ℂ}
    (hC : 0 ≤ C) (hE : 0 ≤ E) (hV : 0 ≤ V)
    (he : ∀ i < N, e i ≤ width E i) (hv : ∀ i < N, v i ≤ width V i)
    (ha : ∀ i < N, ‖a i‖ ≤ C*(v i+e i)) :
    ‖∑ i ∈ Finset.range N, a i‖ ≤ 2*C*(V+E) := by
  refine (norm_sum_le ..).trans ?_
  refine (le_abs_self _).trans (log_total (a:=fun i => ‖a i‖) hC hE hV he hv ?_)
  exact fun i hi => by rw [abs_norm]; exact ha i hi

def factor (z b c : ℂ) := Complex.exp z * (1+b) / (1+c)

theorem near_one {z b c : ℂ} (hz : ‖z‖ ≤ 1/50) (hb : ‖b‖ ≤ 1/50) (hc : ‖c‖ ≤ 1/50) :
    ‖factor z b c - 1‖ ≤ 1/10 := by
  have hh : 49/50 ≤ ‖1+c‖ := by
    have ht := norm_sub_norm_le (1:ℂ) (-c)
    rw [sub_neg_eq_add,norm_neg,norm_one] at ht; linarith
  have hp : 0 < ‖1+c‖ := by linarith
  have he := Complex.norm_exp_sub_one_le (x:=z) (by linarith)
  have h₀ : ‖(1:ℂ)+b‖ ≤ 51/50 := by
    have ht := norm_add_le (1:ℂ) b
    rw [norm_one] at ht; linarith
  rw [factor,div_sub_one (norm_pos_iff.mp hp),norm_div,div_le_iff₀ hp,
    show Complex.exp z * (1+b) - (1+c) = (Complex.exp z - 1)*(1+b) + (b-c) by ring]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul]
  linarith [mul_le_mul (show ‖Complex.exp z - 1‖ ≤ 2/50 by linarith) h₀
    (norm_nonneg _) (by norm_num),norm_sub_le b c]

theorem real_part {z b c : ℂ} (hz : ‖z‖ ≤ 1/50) (hb : ‖b‖ ≤ 1/50) (hc : ‖c‖ ≤ 1/50) :
    (factor z b c).re ∈ Icc (9/10) (11/10) := by
  have h := (Complex.abs_re_le_norm _).trans (near_one hz hb hc)
  rw [Complex.sub_re,Complex.one_re] at h
  exact ⟨by linarith [(abs_le.mp h).1],by linarith [(abs_le.mp h).2]⟩

theorem controlled_ratio {C E V D : ℝ} {N : ℕ} {v e : ℕ → ℝ} {a : ℕ → ℂ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (h₁ : 8*(C+1)*E ≤ V) (h₂ : 32*C*V ≤ 1) (h₃ : 100*D*(V+E) ≤ 1)
    (hi : v 0 ≤ V)
    (he : ∀ i ≤ N, 0 ≤ e i ∧ e i ≤ width E i)
    (hv : ∀ i ≤ N, 0 ≤ v i)
    (hs : ∀ i < N, v i ≤ width V i →
      v (i+1) ≤ v i/4 + C*e i + C*(v i+e i)^2)
    (ha : ∀ i < N, ‖a i‖ ≤ D*(v i+e i))
    {b c : ℂ} (hb : ‖b‖ ≤ 1/50) (hc : ‖c‖ ≤ 1/50) :
    (factor (∑ i ∈ Finset.range N, a i) b c).re ∈ Icc (9/10) (11/10) := by
  have hw := compare_scales hC hE h₁ h₂ hi he hv hs
  exact real_part ((scaled_log hD hE ((hv 0 (Nat.zero_le _)).trans hi)
    (fun i h => (he i h.le).2) (fun i h => hw i h.le) ha).trans (by linarith)) hb hc

end Scale
end Plaquette
