module

public import Plaquette.AuroraCube
public import Plaquette.AuroraScale
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Separate costs of the thermal midpoint and quantum fluctuation. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Crystal.Light.Aurora
open Filter Topology Real
open scoped ComplexConjugate
set_option synthInstance.maxSize 4096
variable {n d N : ℕ} {b g β α : ℝ}

variable [NeZero n] {Q : Mode n d → ℝ} {E : Table n d}
theorem quantum (h : Admits Q E) (he : ∀ x y, |E x y| ≤ 0.000001)
    (hn : 2 ≤ n) (hu : n ≤ 3) (hd : 10^24 ≤ d) :
    mass ramp Q ≤ (1.001/4*diagonal n+0.000002)*vol n d := by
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
  linarith only [ht,hh',mul_le_mul_of_nonneg_right (diagonal_bound hn hu hd) (vol_pos n d).le]

theorem center_mass {X : Table n d} (h : Admits Q E)
    (he : ∀ x y, |E x y| ≤ 0.000001) (hn : 2 ≤ n) (hu : n ≤ 3) (hd : 10^24 ≤ d)
    (hb : 100*start n d ≤ b) (hx : ∀ t : Mode n d, t.1 ≠ 0 → b*spectral X t ≤ Q t) :
    mass mask (spectral X) ≤ middle n * vol n d := by
  have h₀ : 0 < b := by linarith only [hb,hot n d]
  apply le_of_mul_le_mul_left _ h₀
  calc
    _ ≤ mass mask Q := by
      simp only [mass,mul_sum]
      apply sum_le_sum
      intro t _
      by_cases ht : t.1 = 0
      · rcases t with ⟨k,q⟩
        change k = 0 at ht
        simp [ht,mask_cost_zero]
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hx _ ht) (cost_nn _)
    _ ≤ _ := (thermal_price h he hn hu (by omega)).trans
      ((mul_le_mul_of_nonneg_right (thermal hb) (vol_pos n d).le).trans_eq (mul_assoc ..))

theorem available (n : ℕ) :
    (4*0.62^2)*(1.001/4*diagonal n+0.000002)/(8*0.62)
      + (0.00002+middle n+2/10^10) + 0.0009 ≤
      0.831*0.62/8+0.001-0.85*loss n-0.000001 := by
  unfold diagonal middle loss
  split <;> norm_num

end Crystal.Light.Aurora
end Plaquette
