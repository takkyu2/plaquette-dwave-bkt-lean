module

public import Plaquette.LightSpatial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Weighted spectral inequalities with the constant tests removed. -/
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

def size (t : Mode n d) := ∑ x, field t x ^ 2
def energyRate (t : Mode n d) := scale (freq t)
def traceRate (t : Mode n d) := heat (freq t)

theorem cost_nn (t : Mode n d) : 0 ≤ cost mask t :=
  div_nonneg (mask_unit (speed_bound t.1)).1 (vol_pos n d).le

theorem mass_sub (h : ℝ → ℝ) (P Q : Mode n d → ℝ) :
    mass h (fun t => P t - Q t) = mass h P - mass h Q := by
  simp only [mass,mul_sub,sum_sub_distrib]

theorem spectral_sub (P Q : Grid n d → Grid n d → ℝ) :
    spectral (fun x y => P x y - Q x y) = (fun t => spectral P t - spectral Q t) := by
  ext
  simp only [spectral,mul_sub,sum_sub_distrib]

theorem mass_le {P Q : Grid n d → Grid n d → ℝ} {h : ℝ → ℝ} {p : ℝ}
    (hh : ∑ x : Grid n d, |back h x| ≤ 2) (hp : 0 ≤ p) (he : ∀ x y, |P x y - Q x y| ≤ p) :
    mass h (spectral P) ≤ mass h (spectral Q) + 2*p*vol n d := by
  have he' := contact_bound hp hh (B:=fun x y => P x y - Q x y) he
  rw [spectral_sub,mass_sub] at he'
  linarith only [(abs_le.mp he').2]

theorem size_sum (k : Grid n d) : ∑ b, size (k,b) = vol n d := by
  simp only [size,field]; rw [sum_comm]
  simp only [wave_norm,sum_const,card_univ,nsmul_eq_mul,mul_one,vol]

theorem size_weight (h : ℝ → ℝ) :
    ∑ t : Mode n d, cost h t * size t = ∑ k : Grid n d, h (speed k) := by
  simp only [Fintype.sum_prod_type,cost,freq,← mul_sum,size_sum,
    div_mul_cancel₀ _ (vol_pos n d).ne']

theorem paid_size : ∑ t : Mode n d, pay t * size t = diag n d * vol n d := by
  rw [diag,div_mul_cancel₀ _ (vol_pos n d).ne']
  exact size_weight weight

theorem mass_cap {Q : Mode n d → ℝ} (hq : ∀ t, 0 ≤ Q t) :
    mass mask Q ≤ mass (fun _ => 1) Q := by
  refine sum_le_sum fun t _ => mul_le_mul_of_nonneg_right ?_ (hq t)
  exact div_le_div_of_nonneg_right (mask_unit (speed_bound t.1)).2 (vol_pos n d).le

theorem scale_gates {z : ℝ} (h : |z| ≤ 1) :
    weight z * scale z = mask z ∧
    weight z * scale z ^ 2 = ramp z ∧
    ramp z * heat z = weight z := by
  by_cases he : z = 1
  · norm_num [he,weight,mask,ramp,scale]
  have hp : scale z ≠ 0 := mt (scale_zero h).mp he
  unfold weight mask ramp heat
  rw [mask,ite_eq_right he,← scale_sq h]
  field_simp
  simp

theorem scale_cost (t : Mode n d) :
    pay t * energyRate t = cost mask t ∧
    pay t * energyRate t ^ 2 = cost ramp t ∧
    cost ramp t * traceRate t = pay t := by
  obtain ⟨ha,hb,hc⟩ := scale_gates (speed_bound t.1)
  simp only [cost,pay,energyRate,freq,traceRate,div_mul_eq_mul_div,ha,hb,hc,true_and]

theorem ramp_nn (t : Mode n d) : 0 ≤ cost ramp t := by
  rw [← (scale_cost t).2.1]
  exact mul_nonneg (pay_nn _) (sq_nonneg _)

variable [NeZero n]

theorem mask_cost_zero (b : Bool) : cost mask ((0 : Grid n d),b) = 0 := by
  simp [cost,mask,freq]
theorem ramp_cost_zero (b : Bool) : cost ramp ((0 : Grid n d),b) = 0 := by
  simp [cost,ramp,mask,freq]
theorem pay_zero (b : Bool) : pay ((0 : Grid n d),b) = 0 := by
  simp [pay,weight,scale,freq]

omit [NeZero n] in
theorem mass_thermal : ∑ t : Mode n d, cost mask t * (traceRate t * size t) ≤
    ∑ k : Grid n d, heat (speed k) := by
  rw [← size_weight heat]
  refine sum_le_sum fun t _ => ?_
  rw [← mul_assoc,traceRate,cost,cost,div_mul_eq_mul_div]
  refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (vol_pos n d).le)
    (sum_nonneg fun _ _ => sq_nonneg _)
  exact mul_le_of_le_one_left
    (inv_nonneg.mpr (sub_nonneg.mpr (abs_le.mp (speed_bound t.1)).2))
    (mask_unit (speed_bound t.1)).2

end Light
end Crystal
end Plaquette
