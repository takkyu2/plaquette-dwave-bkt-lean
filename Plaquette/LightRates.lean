module

public import Plaquette.LightWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The contact errors are tested only after the Fourier sums have been taken. -/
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

variable [NeZero n] {Q : Mode n d → ℝ} {E : Grid n d → Grid n d → ℝ}

def Admits (Q : Mode n d → ℝ) (E : Grid n d → Grid n d → ℝ) :=
  ∀ t : Mode n d, t.1 ≠ 0 →
    Q t ≤ (1.001/4) * (traceRate t * size t) + spectral E t

theorem quantum_price (h : Admits Q E) (he : ∀ x y, |E x y| ≤ 0.000001)
    (hn : 2 ≤ n) (hu : n ≤ 3) (hd : 10^24 ≤ d) :
    mass ramp Q ≤ (1.001/4*0.831+0.000002)*vol n d := by
  have hh (t : Mode n d) :
      cost ramp t * Q t ≤ (1.001/4) * (pay t * size t) + cost ramp t * spectral E t := by
    by_cases hz : t.1 = 0
    · rcases t with ⟨k,b⟩
      change k = 0 at hz
      simp only [hz,ramp_cost_zero,pay_zero,zero_mul,mul_zero,add_zero,le_rfl]
    refine (mul_le_mul_of_nonneg_left (h t hz) (ramp_nn t)).trans_eq ?_
    rw [mul_add,mul_left_comm,← mul_assoc (cost _ _),(scale_cost t).2.2]
  have ht := sum_le_sum (s:=univ) fun t _ => hh t
  simp only [sum_add_distrib,← mul_sum,paid_size] at ht
  have hh' := (abs_le.mp (contact_bound (by norm_num) back_ramp_norm he)).2
  unfold mass at *
  linarith only [ht,hh',mul_le_mul_of_nonneg_right (diag_bound hn hu hd) (vol_pos n d).le]

theorem thermal_price (h : Admits Q E) (he : ∀ x y, |E x y| ≤ 0.000001)
    (hn : 2 ≤ n) (hu : n ≤ 3) (hd : 2 ≤ d) :
    mass mask Q ≤ (1.001/4*tempCost n d+0.000002)*vol n d := by
  have hh (t : Mode n d) : cost mask t * Q t ≤
      (1.001/4) * (cost mask t * (traceRate t * size t)) + cost mask t * spectral E t := by
    by_cases hz : t.1 = 0
    · rcases t with ⟨k,b⟩
      change k = 0 at hz
      simp only [hz,mask_cost_zero,zero_mul,mul_zero,add_zero,le_rfl]
    refine (mul_le_mul_of_nonneg_left (h t hz) (cost_nn t)).trans_eq ?_
    rw [mul_add,mul_left_comm]
  have ht := sum_le_sum (s:=univ) fun t _ => hh t
  simp only [sum_add_distrib,← mul_sum] at ht
  have hh' := (abs_le.mp (contact_bound (by norm_num) back_mask_norm he)).2
  unfold mass at *
  linarith only [ht,hh',mass_thermal.trans (temp_bound hn hu hd)]

theorem quantum_mix {C D : Mode n d → ℝ}
    (h : ∀ t : Mode n d, t.1 ≠ 0 →
      (8*0.62)*energyRate t*C t ≤ D t + (4*0.62^2)*energyRate t^2*Q t) :
    (8*0.62) * mass mask C ≤ (∑ t, pay t * D t) + (4*0.62^2)*mass ramp Q := by
  simp only [mass,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  by_cases ht : t.1 = 0
  · rcases t with ⟨k,b⟩
    change k = 0 at ht
    simp [ht,pay_zero,mask_cost_zero,ramp_cost_zero]
  have he := mul_le_mul_of_nonneg_left (h t ht) (pay_nn t)
  rw [← (scale_cost t).1,← (scale_cost t).2.1]
  linarith only [he]

theorem midpoint_mix {Y G : Mode n d → ℝ} {b : ℝ}
    (h : ∀ t : Mode n d, t.1 ≠ 0 →
      b*Y t ≤ 1000000*Q t+0.000001*b*G t) :
    b*mass mask Y ≤ 1000000*mass mask Q + 0.000001*b*mass mask G := by
  simp only [mass,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  by_cases ht : t.1 = 0
  · rcases t with ⟨k,b'⟩
    change k = 0 at ht
    simp [ht,mask_cost_zero]
  linarith only [mul_le_mul_of_nonneg_left (h t ht) (cost_nn t)]

end Light
end Crystal
end Plaquette
