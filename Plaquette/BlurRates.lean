module

public import Plaquette.BlurPower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Finite-scale midpoint control and the original full quantum budget away from the uniform mode. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crystal
namespace Light
open Filter Topology Real

open scoped ComplexConjugate
set_option synthInstance.maxSize 4096
variable {n d : ℕ}

namespace Blur
variable {k : ℕ} {x : ℝ}

theorem nonneg (k : ℕ) (t : Mode n d) : 0 ≤ cost (band k) t :=
  div_nonneg (band_nn _ (speed_bound t.1)) (vol_pos _ _).le

theorem cost_cap (k : ℕ) (t : Mode n d) : cost (band k) t ≤ cost mask t :=
  div_le_div_of_nonneg_right (band_cap _ (speed_bound t.1)) (vol_pos _ _).le

theorem thermal_sum (k : ℕ) :
    ∑ t : Mode n d, cost (band k) t * (traceRate t * size t) ≤ k*vol n d := by
  have hh : (k:ℝ)*vol n d = ∑ t : Mode n d, cost (fun _ => (k:ℝ)) t * size t := by
    rw [size_weight,sum_const,card_univ,nsmul_eq_mul,mul_comm]
  rw [hh]
  refine sum_le_sum fun t _ => ?_
  rw [← mul_assoc,traceRate,cost,cost,div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (band_rate _ (speed_bound t.1)) (vol_pos _ _).le)
    (sum_nonneg fun _ _ => sq_nonneg _)

variable [NeZero n] {Q : Mode n d → ℝ} {E : Grid n d → Grid n d → ℝ}

theorem band_zero (k : ℕ) (b : Bool) : cost (band k) ((0 : Grid n d),b) = 0 := by
  simp [cost,band,low,freq,window,speed_origin]

theorem thermal_price (h : Admits Q E) (he : ∀ x y, |E x y| ≤ 0.000001)
    (k : ℕ) :
    mass (band k) Q ≤ (1.001/4*(k:ℝ)+0.000002)*vol n d := by
  have hh (t : Mode n d) : cost (band k) t * Q t ≤
      (1.001/4) * (cost (band k) t * (traceRate t * size t)) + cost (band k) t * spectral E t := by
    by_cases hz : t.1 = 0
    · rcases t with ⟨u,b⟩
      change u = 0 at hz
      simp only [hz,band_zero,zero_mul,mul_zero,add_zero,le_rfl]
    refine (mul_le_mul_of_nonneg_left (h t hz) (nonneg k t)).trans_eq ?_
    rw [mul_add,mul_left_comm]
  have ht := sum_le_sum (s:=univ) fun t _ => hh t
  simp only [sum_add_distrib,← mul_sum] at ht
  have hh' := (abs_le.mp (contact_bound (by norm_num) (back_band_norm k) he)).2
  unfold mass at *
  linarith only [ht,hh',thermal_sum (n:=n) (d:=d) k]

theorem midpoint_mix (k : ℕ) {Y G : Mode n d → ℝ} {b : ℝ}
    (h : ∀ t : Mode n d, t.1 ≠ 0 →
      b*Y t ≤ 1000000*Q t+0.000001*b*G t) :
    b*mass (band k) Y ≤ 1000000*mass (band k) Q + 0.000001*b*mass (band k) G := by
  simp only [mass,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  by_cases ht : t.1 = 0
  · rcases t with ⟨u,b'⟩
    change u = 0 at ht
    simp [ht,band_zero]
  linarith only [mul_le_mul_of_nonneg_left (h t ht) (nonneg k t)]

theorem quantum (k : ℕ) {C D : Mode n d → ℝ}
    (hd : ∀ t, 0 ≤ D t) (hq : ∀ t, 0 ≤ Q t)
    (h : ∀ t : Mode n d, t.1 ≠ 0 →
      (8*0.62)*energyRate t*C t ≤ D t + (4*0.62^2)*energyRate t^2*Q t) :
    (8*0.62) * mass (band k) C ≤ (∑ t, pay t * D t) + (4*0.62^2)*mass ramp Q := by
  let V (t : Mode n d) := max 0 (C t)
  have hh : mass (band k) C ≤ mass mask V := by
    refine sum_le_sum fun t _ => ?_
    exact (mul_le_mul_of_nonneg_left (le_max_right _ _) (nonneg k t)).trans
      (mul_le_mul_of_nonneg_right (cost_cap k t) (le_max_left _ _))
  refine (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 8*0.62)).trans (quantum_mix ?_)
  intro t ht
  unfold V
  rcases le_total 0 (C t) with hc|hc
  · rw [max_eq_right hc];exact h t ht
  rw [max_eq_left hc,mul_zero]
  exact add_nonneg (hd t) (mul_nonneg (by positivity) (hq t))

end Blur

end Light
end Crystal
end Plaquette
