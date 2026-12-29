module

public import Plaquette.JetNeutral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-! Centered first differences and an explicit atomic estimate of the error of replacing any nearby first difference by one of them. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Height
open Tensor

variable {n : ℕ}

variable {X Y : Label n} {a b k m j : ℕ} {r s p q : ℝ} {f g : Face n}

variable {o x : Site n}

def central (o : Site n) (i : Bool) :=
  (1/2:ℝ) • (along n i *ᵥ dot o + along n i *ᵥ dot (o+step i))

theorem central_eq (o : Site n) (i : Bool) :
    central o i = (1/2:ℝ) • (dot (o-step i)-dot (o+step i)) := by
  rw [central,dot_along,dot_along,add_sub_cancel_right,sub_add_sub_cancel]

theorem step_near (o : Site n) (i : Bool) : Near {o} 1 (o+step i) := by
  apply near_center
  rw [add_sub_cancel_left]
  have h := (R_step (0:Site n) i).1
  simpa [R_zero] using h

theorem central_size (r : ℝ) (o : Site n) (i : Bool) :
    AtScale {o} 1 r 1 (central o i) r⁻¹ := by
  have h := AtScale.atom (r:=r) (m:=1) (near_self o 1) [i] (by simp) (by simp)
  have k := AtScale.atom (r:=r) (m:=1) (step_near o i) [i] (by simp) (by simp)
  have hm := (h.add k).mul (1/2)
  rw [List.length_singleton,pow_one,abs_of_pos (by norm_num),
    show (1/2:ℝ)*(r⁻¹+r⁻¹)=r⁻¹ by ring] at hm
  exact hm

theorem central_error (r : ℝ) (o : Site n) (i : Bool) :
    AtScale {o} 1 r 2 (along n i *ᵥ dot o-central o i) ((1/2:ℝ)*r⁻¹^2) := by
  have h := (shift_difference r (step_near o i).center i (is:=[i]) (by simp)).mul (1/2)
  rw [add_sub_cancel_right,List.length_singleton,abs_of_pos (by norm_num)] at h
  rw [central,show along n i *ᵥ dot o -
        (1/2:ℝ) • (along n i *ᵥ dot o + along n i *ᵥ dot (o+step i)) =
        (1/2:ℝ) • (along n i *ᵥ dot o - along n i *ᵥ dot (o+step i)) by
        rw [smul_add,smul_sub,← sub_sub,show ∀ z : Face n, z-(1/2:ℝ) • z=(1/2:ℝ) • z by
          intro z; funext x; simp; ring]]
  exact h

theorem nearest_lead (hr : 0 < r) (h : R (x-o) ≤ a) (i : Bool) :
    AtScale {o} (2*a+1) r 2 (along n i *ᵥ dot x - central o i)
      ((2*(a:ℝ)+1)*r⁻¹*r⁻¹) := by
  have he := (move_atom h hr (is:=[i]) (by simp)).mono (Finset.Subset.refl _)
    (by omega : 2*a ≤ 2*a+1) (by simp : 2 ≤ [i].length+1)
  have hh := (central_error r o i).mono (Finset.Subset.refl _) (by omega : 1 ≤ 2*a+1) le_rfl
  have hm := he.add hh
  rw [List.length_singleton,deriv_step,deriv_nil,deriv_step,deriv_nil,sub_add_sub_cancel] at hm
  exact hm.raise (by rw [show (1:ℕ)+1=2 from rfl]; linarith only [sq_nonneg r⁻¹])

end Height
end Plaquette
