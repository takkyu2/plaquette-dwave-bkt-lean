module

public import Plaquette.March
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The difference between two translated atoms is a sum of atoms of one higher order. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Height
open Tensor

variable {n : ℕ}

variable {o x : Site n} {a j : ℕ} {r : ℝ}

theorem dot_along (i : Bool) (x : Site n) :
    along n i *ᵥ dot x = dot (x-step i)-dot x := by
  funext y
  rw [along_at,Pi.sub_apply]
  simp only [dot,Pi.single_apply,eq_sub_iff_add_eq]

theorem deriv_combine (is : List Bool) (i : Bool) (f : Face n) :
    derivs (is++[i]) f = derivs is (along n i *ᵥ f) := by
  simp [derivs,List.foldr_append]

theorem deriv_sub (is : List Bool) (f g : Face n) :
    derivs is (f-g) = derivs is f - derivs is g := by
  induction is with
  | nil => rfl
  | cons i is ih => rw [deriv_step,ih,mulVec_sub,← deriv_step,← deriv_step]

theorem near_self (o : Site n) (a : ℕ) : Near {o} a o :=
  ⟨o,mem_singleton_self _,by simp [R_zero]⟩

theorem near_center (h : R (x-o) ≤ a) : Near {o} a x := ⟨o,mem_singleton_self _,h⟩

theorem shift_difference (r : ℝ) (h : R (x-o) ≤ a) (i : Bool)
    {is : List Bool} (hl : is.length ≤ 1) :
    AtScale {o} a r (is.length+1) (derivs is (dot (x-step i)) - derivs is (dot x))
      (r⁻¹^(is.length+1)) := by
  have he := AtScale.atom (r:=r) (m:=is.length+1) (near_center h)
    (is++[i]) (by simp) (by simp; omega)
  rw [deriv_combine,dot_along,deriv_sub,List.length_append,List.length_singleton] at he
  exact he

theorem March.difference (h : March o x j) (ha : j ≤ a) (r : ℝ)
    {is : List Bool} (hl : is.length ≤ 1) :
    AtScale {o} a r (is.length+1) (derivs is (dot x)-derivs is (dot o))
      (j*r⁻¹^(is.length+1)) := by
  induction h with
  | start =>
    rw [sub_self,Nat.cast_zero,zero_mul]
    exact .null
  | @plus y k h i ih =>
    have hh := (ih (by omega)).sub (shift_difference r ((h.plus i).length.trans ha) i hl)
    rw [add_sub_cancel_right,sub_sub_sub_cancel_left] at hh
    rw [Nat.cast_succ,add_mul,one_mul]
    exact hh
  | @minus y k h i ih =>
    have hh := (shift_difference r (h.length.trans (by omega : k ≤ a)) i hl).add (ih (by omega))
    rw [sub_add_sub_cancel] at hh
    rw [Nat.cast_succ,add_mul,one_mul,add_comm (_ * _)]
    exact hh

theorem move_atom (h : R (x-o) ≤ a) {r : ℝ} (hr : 0 < r)
    {is : List Bool} (hl : is.length ≤ 1) :
    AtScale {o} (2*a) r (is.length+1) (derivs is (dot x)-derivs is (dot o))
      (2*a*r⁻¹^(is.length+1):ℝ) := by
  obtain ⟨k,hk,hm⟩ := nearby_walk x o
  have he : k ≤ 2*a := by omega
  exact (hm.difference he r hl).raise
    (mul_le_mul_of_nonneg_right (by exact_mod_cast he) (by positivity))

end Height
end Plaquette
