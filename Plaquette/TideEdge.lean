module

public import Plaquette.JadeThree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Uniform cost of one angular edge at all widths up to the fixed capacity. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Angular
open Filter Topology Harmonic Polymer Seed.Coat Coarse.Choices Veil
open scoped Classical ComplexConjugate
variable {n N M : ℕ} {a t : ℝ} {F H : Errors n} {A B S : Part n} {x y z : Site n}
  {j k : Current n} {e : Bond n} {θ : Bond n → ℝ}

variable {b : ℝ} {f : Part n → ℝ}

def tariff (b : ℝ) := 1 + rent b + ∑' i, base b i

theorem tariff_pos (b : ℝ) : 1 ≤ tariff b :=
  le_trans (le_add_of_nonneg_right (rent_pos b).le)
    (le_add_of_nonneg_right (tsum_nonneg fun _ => (Real.exp_pos _).le))

theorem rent_rise (ha : Big a) (h : a ≤ b) : rent a ≤ rent b := by
  have hh := ha.pos
  have hu := hh.trans_le h
  have hi : Theta.low b ≤ Theta.low a :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh.le h 2) (by norm_num))
  have hl : 0 < Theta.low b := by unfold Theta.low;positivity
  rw [rent,rent,Theta.inverseCost,Theta.inverseCost]
  have hm : Theta.mass (Theta.low a) ≤ Theta.mass (Theta.low b) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hl.le hi 3)
  gcongr

theorem edge_price (ha : Big a) (h : a ≤ b)
    (hn : ∀ t, (rent a)⁻¹ ≤ (kernel a N t).re) (t : ℝ) :
    Real.exp (-tariff b) ≤ (kernel a N t).re ∧ (kernel a N t).re ≤ Real.exp (tariff b) := by
  have h₁ := rent_pos b
  have h₂ : 0 ≤ ∑' i, base b i := tsum_nonneg fun _ => (Real.exp_pos _).le
  have ht := Real.add_one_le_exp (tariff b)
  rw [tariff] at ht
  constructor
  · rw [Real.exp_neg]
    refine le_trans ?_ (hn t)
    exact (inv_le_inv₀ (Real.exp_pos _) (rent_pos a)).mpr ((rent_rise ha h).trans (by unfold tariff;linarith))
  have he : Big b := le_trans ha h
  have hh := ha.pos
  refine le_trans (Complex.re_le_norm _) ?_
  rw [expand]
  refine (norm_sum_le ..).trans ?_
  refine le_trans (b:=(∑ i ∈ Theta.band N, base b i)) (sum_le_sum fun i _ => ?_) ?_
  · rw [harmonic,norm_mul,ray_norm,one_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (show 0 < base a i from Real.exp_pos _)]
    rw [base,base,Theta.bell,Theta.bell,Real.exp_le_exp]
    gcongr
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh.le h 2) (by norm_num))
  exact ((absolute he).sum_le_tsum _ fun i _ => (show 0 < base b i from Real.exp_pos _).le).trans
    (by unfold tariff;linarith)

end Angular
end Plaquette
