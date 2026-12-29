module

public import Plaquette.Principal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-! The two dipole coefficients and the error that gains a second inverse power of the new scale. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Height
open Tensor

variable {n : ℕ}

variable {X Y : Label n} {a b k m j : ℕ} {r s p q : ℝ} {f g : Face n}

variable {o : Site n}

abbrev PairVec := Bool → ℝ
def amount (z : PairVec) := ∑ i, |z i|
def primary (o : Site n) (z : PairVec) := ∑ i, z i • central o i
def axisZ (i : Bool) : PairVec := Pi.single i 1

theorem amount_pos (z : PairVec) : 0 ≤ amount z := sum_nonneg fun _ _ => abs_nonneg _

theorem amount_add (u v : PairVec) : amount (u+v) ≤ amount u + amount v := by
  simp only [amount,Pi.add_apply,← sum_add_distrib]
  exact sum_le_sum fun i _ => abs_add_le _ _

theorem amount_scale (t : ℝ) (u : PairVec) : amount (t • u) = |t| * amount u := by
  simp [amount,mul_add,abs_mul]

theorem primary_add (o : Site n) (u v : PairVec) :
    primary o (u+v) = primary o u + primary o v := by
  simp only [primary,Pi.add_apply,add_smul,sum_add_distrib]

theorem primary_scale (o : Site n) (t : ℝ) (u : PairVec) :
    primary o (t • u) = t • primary o u := by
  simp only [primary,Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum]

theorem amount_unit (i : Bool) : amount (axisZ i) = 1 := by
  cases i <;> norm_num [amount,axisZ,Pi.single_apply]

theorem primary_unit (o : Site n) (i : Bool) : primary o (axisZ i) = central o i := by
  cases i <;> simp [primary,axisZ,Pi.single_apply]

theorem primary_cost (o : Site n) (u : PairVec) (r : ℝ) :
    AtScale {o} 1 r 1 (primary o u) (amount u*r⁻¹) := by
  rw [primary,amount,Finset.sum_mul]
  exact AtScale.sum fun i _ => (central_size r o i).mul (u i)

theorem AtScale.lead (h : AtScale {o} a r 1 f p) (hr : 0 < r) :
    ∃ u : PairVec, amount u ≤ r*p ∧
      AtScale {o} (2*a+1) r 2 (f-primary o u) ((1+(2*a+1)*r⁻¹)*p) := by
  induction h with
  | null =>
    refine ⟨0,by simp [amount],?_⟩
    simpa [primary] using (AtScale.null (X:={o}) (a:=2*a+1) (r:=r) (m:=2))
  | @atom x hx is hl hu =>
    cases is with
    | nil => simp at hl
    | cons i is =>
      cases is with
      | nil =>
        refine ⟨axisZ i,?_,?_⟩
        · rw [amount_unit,List.length_singleton,pow_one,mul_inv_cancel₀ hr.ne']
        rw [primary_unit,List.length_singleton,pow_one]
        exact (nearest_lead hr hx.center i).raise
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity))
      | cons t is =>
        refine ⟨0,by simp only [amount,Pi.zero_apply,abs_zero,sum_const_zero]; positivity,?_⟩
        rw [show primary o 0 = 0 by simp [primary],sub_zero]
        exact (AtScale.atom (hx.mono (by omega : a ≤ 2*a+1) (Finset.Subset.refl _))
          _ (by simp) hu).raise (le_mul_of_one_le_left (by positivity)
            (le_add_of_nonneg_right (by positivity)))
  | add _ _ ih ik =>
    obtain ⟨u,hu,he⟩ := ih
    obtain ⟨v,hv,hf⟩ := ik
    refine ⟨u+v,(amount_add ..).trans (by rw [mul_add]; exact add_le_add hu hv),?_⟩
    rw [primary_add,add_sub_add_comm,mul_add]
    exact he.add hf
  | mul _ t ih =>
    obtain ⟨u,hu,he⟩ := ih
    refine ⟨t • u,?_,?_⟩
    · rw [amount_scale,mul_left_comm r]
      exact mul_le_mul_of_nonneg_left hu (abs_nonneg _)
    rw [primary_scale,← smul_sub,mul_left_comm]
    exact he.mul t
  | raise _ he ih =>
    obtain ⟨u,hu,hf⟩ := ih
    exact ⟨u,hu.trans (mul_le_mul_of_nonneg_left he hr.le),
      hf.raise (mul_le_mul_of_nonneg_left he (by positivity))⟩

end Height
end Plaquette
