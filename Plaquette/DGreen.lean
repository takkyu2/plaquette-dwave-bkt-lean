module

public import Plaquette.BandSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! Off-diagonal Green function estimates in real space. The constants are uniform in the period. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Height
open Tensor

variable {n : ℕ}

theorem span_mono {i j : ℕ} (h : i ≤ j) : spanR i ≤ spanR j := Nat.pow_le_pow_right (by decide) h

theorem top_scale (n : ℕ) : ∃ j, spanR j ≤ side n ∧ side n ≤ 2*spanR j := by
  refine ⟨Nat.log 2 (side n),Nat.pow_log_le_self _ (by unfold side; omega),?_⟩
  rw [← span_next]
  exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (side n)).le

theorem Within.derivs_bound {r : ℕ} {o : Site n} {f : Face n} (h : Within o r f)
    (is : List Bool) : Within o (r+is.length) (derivs is f) := by
  induction is with
  | nil => exact h
  | cons i is ih =>
    intro x hx
    rw [List.length_cons] at hx
    rw [deriv_step,along_at,ih (x+step i) (by
        rw [show x+step i-o=x-o+step i by abel]
        have := (R_step (x-o) i).2; omega),ih x (by omega),sub_zero]

theorem dot_within (y : Site n) : Within y 0 (dot y) := by
  intro x hx
  have h : x ≠ y := fun he => by rw [he,sub_self,R_zero] at hx; omega
  simp [dot,h]

theorem far_bound (j : ℕ) {is : List Bool} (hk : is.length ≤ 10)
    (x y : Site n) (h : 35*(spanR j:ℝ) < 1+(R (x-y):ℝ)) :
    derivs is (slice n j *ᵥ dot y) x = 0 := by
  have hh : 35*spanR j < 1+R (x-y) := by exact_mod_cast h
  have := span_pos j
  exact (slice_local n j (dot_within y)).derivs_bound is x (by omega)

theorem sharp_green {is : List Bool} (hi : is ≠ []) (hk : is.length ≤ 10)
    (x y : Site n) :
    (1+(R (x-y):ℝ))^is.length*|derivs is (inverseL n *ᵥ dot y) x| ≤
      3200*105^is.length := by
  obtain ⟨j,hj,hj'⟩ := top_scale n
  let D : ℝ := 1+(R (x-y):ℝ)
  have he : D ≤ 35*spanR j := by
    have hs := span_pos j
    have hr := R_size (x-y)
    have ha : 1+R (x-y) ≤ 35*spanR j := by omega
    unfold D; exact_mod_cast ha
  have ha := tail_bound hj hj' hk x y
  have hb := sum_cut (C:=800*3^is.length) (D:=D) (by positivity)
    (by unfold D; positivity) (k:=is.length) (by exact List.length_pos_of_ne_nil hi)
    (j:=j) (fun i => derivs is (slice n i *ᵥ dot y) x)
    (fun i h => slice_bound ((span_mono h.le).trans hj) hk x y)
    (fun i _ => far_bound i hk x y)
  rw [full_deriv hi j,Pi.add_apply,Finset.sum_apply]
  refine (mul_le_mul_of_nonneg_left (abs_add_le ..) (by positivity)).trans ?_
  rw [mul_add]
  have hc := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (show 0 ≤ D by unfold D; positivity) he is.length)
    (abs_nonneg (derivs is ((inverseL n*blur n j) *ᵥ dot y) x))
  rw [mul_pow,mul_assoc] at hc
  have hd := hc.trans (mul_le_mul_of_nonneg_left ha (by positivity))
  refine (add_le_add hd hb).trans_eq ?_
  rw [show (105:ℝ) = 35*3 by norm_num,mul_pow]
  ring

end Height
end Plaquette
