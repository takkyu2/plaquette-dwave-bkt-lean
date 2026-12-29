module

public import Plaquette.AxisFund
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Summing over destinations before taking the local norm saves the two powers of the old length. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test
open Height hiding flat

variable {n j k d a : ℕ} {X Y Z₀ : Label n} {s h M N W b : ℝ}
    {P Q : Packet n} {o : Site n}
variable {α : Type} {G H J : Contact α} {A B C D E U V : Finset α} {x y : α}
    {X₀ Y₀ : α → Label n} {p u : α → Packet n} {w : α → ℂ} {m v : α → ℝ}

variable {F K L : Batch n} {q w₀ : Label n → ℝ} {r t₀ p₀ : ℝ} {t : ℂ}

variable {ρ : ℝ} (c : Setup n s h j k b r ρ)

include c

theorem Setup.tensor_total (a : Rates s h j r F q M) (i l : Bool) :
    ∑ o, ‖tensor j k F o i l‖ ≤
    price2 (lengthR j) h * ∑ X ∈ labels n j, paidRate j r id q X := by
  refine le_trans (sum_le_sum fun o _ => norm_sum_le (labels n j)
    (fun X => funded j (axisWeight j k F i l) X o)) ?_
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun X hx => ?_
  have hn := (mem_labels.mp hx).1
  have hq := a.good X hx
  by_cases ht : tiles j X ≤ 1
  · rw [paidRate,id_eq,small_charge ht,one_mul,← total_share hn (price2 (lengthR j) h * q X)]
    simp only [funded,valid,ht,true_and,apply_ite norm,norm_zero]
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
    refine sum_le_sum fun o ho => ?_
    rw [axisWeight,norm_mul]
    exact mul_le_mul_of_nonneg_left (hq.cost.amplitude_le c.wide.scale_lt.le c.pos
      (small_of_tiles ht ho) c.wide.fits_moment i l) (norm_nonneg _)
  simp only [funded,valid,ht,false_and,ite_false,norm_zero,sum_const_zero]
  exact mul_nonneg (sq_nonneg _) (a.pay.nonneg X hx)

theorem Setup.tensor_bound (a : Sized s h j r F M) (g : Isotropic j k F) :
    ‖tensor j k F 0 false false‖ ≤ (1000/h)^2*M := by
  obtain ⟨q,d⟩ := a
  have hp := c.tensor_total d false false
  simp_rw [g.equal _ false] at hp
  rw [sum_const,card_univ,card_site,nsmul_eq_mul,Nat.cast_pow] at hp
  have he := d.pay.total c.fit (fun _ hx => (mem_labels.mp hx).1)
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<(side n:ℝ)^2 by positivity)
  refine hp.trans ?_
  calc
    _ = (1000/h)^2 * (lengthR j^2 * ∑ X ∈ labels n j, paidRate j r id q X) := by
      unfold price2; ring
    _ ≤ (1000/h)^2 * ((side n:ℝ)^2*M) := mul_le_mul_of_nonneg_left he (sq_nonneg _)
    _ = _ := by ring

def axisCost (h : ℝ) := (1000/h)^2*Real.exp 1

theorem Setup.increase (a : Sized s h j r F M) (g : Isotropic j k F) :
    |changeT j k F| ≤ axisCost h*M := by
  rw [changeT,abs_mul,abs_of_pos (factor_pos ..),axisCost,mul_right_comm]
  exact mul_le_mul ((Complex.abs_re_le_norm _).trans (c.tensor_bound a g))
    (factor_small c.wide.fits c.wide.dial_le _ _) (factor_pos ..).le (mul_nonneg (sq_nonneg _) a.base)

end Coarse
end Plaquette
