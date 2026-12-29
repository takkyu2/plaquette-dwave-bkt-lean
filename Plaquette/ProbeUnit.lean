module

public import Plaquette.ProbeAdd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Energy of one first or second difference, from the diagonal of a smooth positive operator. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Height
open Tensor

variable {n : ℕ}


def primitive (i : Bool) (f : Face n) : Flow n := fun a =>
  if a then (if i then 0 else f) else (if i then -f else 0)

theorem curl_primitive (i : Bool) (f : Face n) : curl (primitive i f) = along n i *ᵥ f := by
  cases i <;> simp [curl,primitive,mulVec_neg]

theorem primitive_support {X : Label n} {a : ℕ} {f : Face n} (h : Lives X a f) (i : Bool) :
    Reaches X a (primitive i f) := by
  intro j
  have hz : Lives X a 0 := fun _ hx => absurd rfl hx
  have hn : Lives X a (-f) := by simpa using h.smul (-1)
  cases i <;> cases j <;> simp only [primitive,Bool.false_eq_true,ite_true,ite_false] <;> assumption

theorem primitive_cost (j : ℕ) (i : Bool) (f : Face n) :
    balance (reg n j) (probe j (primitive i f)) (probe j (primitive i f)) ≤
      f ⬝ᵥ (smooth n j *ᵥ f) := by
  apply (probe_cost j _).trans_eq
  cases i <;> simp [edge,softened,primitive,mulVec_neg]

variable {j : ℕ}

theorem unit_value (hr : spanR j ≤ side n) (x : Site n) :
    dot x ⬝ᵥ (smooth n j *ᵥ dot x) ≤ 4096*((spanR j:ℝ)⁻¹)^2 := by
  have hp : 0 < (spanR j:ℝ) := by exact_mod_cast span_pos _
  have hh := smooth_bound hr (is:=[]) (by decide) x x
  rw [List.length_nil,deriv_nil,pow_zero,mul_one,zero_add] at hh
  rw [dot_eq,inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)).trans
    ((mul_comm ..).trans_le (hh.trans (by norm_num)))

theorem step_value (hr : spanR j ≤ side n) (x : Site n) (a : Bool) :
    (along n a *ᵥ dot x) ⬝ᵥ (smooth n j *ᵥ (along n a *ᵥ dot x)) ≤
      4096*((spanR j:ℝ)⁻¹^2)^2 := by
  have hp : 0 < (spanR j:ℝ) := by exact_mod_cast span_pos _
  let z := along n a *ᵥ (smooth n j *ᵥ dot x)
  have hh := smooth_bound hr (is:=[a,a]) (by simp) (x-step a) x
  change (spanR j:ℝ)^4*|(along n a *ᵥ z) (x-step a)| ≤ 408*3^2 at hh
  rw [along_at,sub_add_cancel,abs_sub_comm] at hh
  rw [smooth,filter_along,dotProduct_comm,dotProduct_mulVec,← mulVec_transpose]
  change ((along n a)ᵀ *ᵥ z) ⬝ᵥ dot x ≤ _
  rw [dotProduct_comm,dot_eq,back_at,← pow_mul,inv_pow,← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans
    ((mul_comm ..).trans_le (hh.trans (by norm_num)))

end Height
end Plaquette
