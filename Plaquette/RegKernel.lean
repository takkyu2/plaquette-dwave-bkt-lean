module

public import Plaquette.RegBasis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The diagonal reserve preserves all derivative estimates through order ten. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Height
open Tensor

variable {n : ℕ}

theorem deriv_add (is : List Bool) (f g : Face n) :
    derivs is (f+g) = derivs is f + derivs is g := by
  induction is with
  | nil => rfl
  | cons i is ih => rw [deriv_step,ih,mulVec_add,← deriv_step,← deriv_step]

theorem deriv_smul (is : List Bool) (c : ℝ) (f : Face n) :
    derivs is (c • f) = c • derivs is f := by
  induction is with
  | nil => rfl
  | cons i is ih => rw [deriv_step,ih,mulVec_smul,← deriv_step]

theorem deriv_sum {ι : Type} (is : List Bool) (s : Finset ι) (f : ι → Face n) :
    derivs is (∑ i ∈ s, f i) = ∑ i ∈ s, derivs is (f i) := by
  induction is with
  | nil => rfl
  | cons i is ih => simp only [deriv_step,ih,mulVec_sum]

theorem deriv_bound {M : ℝ} {f : Face n} (h : ∀ x, |f x| ≤ M)
    (is : List Bool) (x : Site n) : |derivs is f x| ≤ 2^is.length * M := by
  induction is generalizing x with
  | nil => simpa [deriv_nil] using h x
  | cons i is ih =>
    rw [deriv_step,along_at,List.length_cons,pow_succ]
    exact (abs_sub ..).trans ((add_le_add (ih _) (ih _)).trans_eq (by ring))

theorem dot_abs (x y : Site n) : |dot y x| ≤ 1 := by
  simp [dot,Pi.single_apply]; split <;> norm_num

theorem lap_dot (y x : Site n) : |(lap n *ᵥ dot y) x| ≤ 8 := by
  rw [lap_at]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine (sum_le_sum (g:=fun _ => (4:ℝ)) ?_).trans (by simp; norm_num)
  intro i _
  rw [abs_le]
  have h := abs_le.mp (dot_abs x y)
  have k := abs_le.mp (dot_abs (x+step i) y)
  have l := abs_le.mp (dot_abs (x-step i) y)
  constructor <;> linarith

theorem price_add {r x y a b c : ℝ} {j k : ℕ} (hr : 1 ≤ r)
    (ha : r^k*|a| ≤ x) (hb : r^12*|b| ≤ 1) (hc : |c| ≤ 2^j*y)
    (hk : k ≤ 12) (hy : 0 ≤ y) : r^k*|a+b*c| ≤ x + 3^j*y := by
  have hr' := zero_le_one.trans hr
  have he := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr hk) (abs_nonneg b)).trans hb
  refine (mul_le_mul_of_nonneg_left (abs_add_le a (b*c)) (by positivity)).trans ?_
  rw [abs_mul,mul_add,← mul_assoc]
  exact add_le_add ha ((mul_le_of_le_one_left (abs_nonneg _) he).trans
    (hc.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num)
      (show (2:ℝ) ≤ 3 by norm_num) _) hy)))

theorem inc_bound {j : ℕ} (hr : spanR j ≤ side n) {is : List Bool} (hk : is.length ≤ 10)
    (x y : Site n) :
    (spanR j:ℝ)^is.length * |derivs is (inc n j *ᵥ dot y) x| ≤ 801*3^is.length := by
  rw [inc_eq,add_mulVec,smul_mulVec,one_mulVec,deriv_add,deriv_smul,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul]
  refine (price_add (by exact_mod_cast span_pos j) (slice_bound hr hk x y) (hold_price j)
    (deriv_bound (fun z => dot_abs z y) is x) (by omega) (by norm_num)).trans_eq ?_
  ring

theorem smooth_bound {j : ℕ} (hr : spanR j ≤ side n) {is : List Bool} (hk : is.length ≤ 10)
    (x y : Site n) :
    (spanR j:ℝ)^(is.length+2) * |derivs is (smooth n j *ᵥ dot y) x| ≤ 408*3^is.length := by
  rw [smooth_eq,add_mulVec,smul_mulVec,deriv_add,deriv_smul,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul]
  refine (price_add (by exact_mod_cast span_pos j) (blur_bound hr hk x y) (hold_abs j)
    (deriv_bound (lap_dot y) is x) (by omega) (by norm_num)).trans_eq ?_
  ring

end Height
end Plaquette
