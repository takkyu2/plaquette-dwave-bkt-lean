module

public import Plaquette.TiltRemain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Pointwise domination of the new weighted single-input price by three separately summable terms. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test
open Height hiding flat

variable {n j k d : ℕ} {X Y : Label n} {o x y : Site n} {P Q : Packet n}
    {F : Batch n} {i l : Bool} {t : ℝ}

variable {s h b r M N : ℝ} {I : Flow n} {φ ψ : Face n} {U : Test.Z n}
    {T : Tagged n → ℂ}

variable {D : Background n} {G : Batch n} {v : State n} {Y₀ : Label n}

def force (h : ℝ) := chargeUp h + allocCost h

theorem force_pos (h : ℝ) : 0 < force h :=
  add_pos_of_pos_of_nonneg (chargeUp_pos h) (zero_le_one.trans (alloc_one h))

def allocated (h : ℝ) (q : Label n → ℝ) := quota (fun X => allocCost h*q X)

def oneFee (D : Background n) (j : ℕ) (l₀ h : ℝ) (q w : Label n → ℝ) :=
  disburse (residualFee D j l₀ h q w) (funded j (allocated h q))

theorem fees_sum (hx : X.Nonempty) (ht : tiles j X ≤ 1) (h : ℝ) (q : Label n → ℝ) :
    ∑ o, funded j (allocated h q) X o = allocCost h*q X := by
  simp [funded,valid,ht,allocated,quota,total_share hx]

variable {ρ : ℝ} (c : Setup n s h j k b r ρ)

include c

theorem Setup.lossPos : 0 ≤ oneLoss b s h := by
  have := token_pos (show 0 < h/2 by linarith [c.pos]) c.wide.pos
  have := damp_pos s
  unfold oneLoss lossOne; positivity

theorem Setup.one_price (D : Background n) (hx : X ∈ labels n j)
    {q w : Label n → ℝ} (hq : 0 ≤ q X) (hw : 0 ≤ w X) :
    paidRate k r id (oneFee D j (oneLoss b s h) h q w) X ≤
      (r⁻¹ * paidRate j r id w X + oneLoss b s h * D.nearby j (paidRate j r id w) X)
       + force h * paidRate j r id q X := by
  have hv := mul_nonneg (inv_pos.mpr c.rpos).le hw
  have hp := mul_nonneg (chargeUp_pos h).le hq
  have hr := c.one
  by_cases ht : tiles j X ≤ 1
  · have hs := (tiles_le c.wide.scale_lt.le (Subset.refl X)).trans ht
    simp only [oneFee,disburse,residualFee,ht,ite_true,fees_sum (mem_labels.mp hx).1 ht,
      Background.nearby,paidRate,id_eq,small_charge ht,small_charge hs,one_mul,force]
    split <;> linarith

  have hn := mul_nonneg (charge_pos hr j X).le hw
  have hm : 0 ≤ D.nearby j (paidRate j r id w) X := by
    rw [Background.nearby]
    split
    · exact le_rfl
    exact hn
  refine (le_trans ?_ (le_add_of_nonneg_right
    (mul_nonneg (force_pos h).le (mul_nonneg (charge_pos hr j X).le hq))))
  refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg c.lossPos hm))
  simp only [paidRate,id_eq,oneFee,disburse,residualFee,funded,valid,ht,ite_false,
    false_and,sum_const_zero,add_zero]
  rw [← mul_assoc]
  have he := c.wide.large_save hx (by omega) hr
  apply mul_le_mul_of_nonneg_right _ hw
  exact le_trans (inv_mul_cancel_left₀ c.rpos.ne' _).symm.le
    (mul_le_mul_of_nonneg_left he (inv_pos.mpr c.rpos).le)

end Coarse
end Plaquette
